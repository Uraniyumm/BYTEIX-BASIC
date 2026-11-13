// game_creation.c

#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <errno.h>

#define PATH_BUFFER_SIZE 4096
#define INPUT_BUFFER_SIZE 4096

int read_input(const char *prompt, char *buffer, size_t size) {
    printf("%s", prompt);
    fflush(stdout);

    if (fgets(buffer, size, stdin) == NULL)
        return 0;

    if (strchr(buffer, '\n') == NULL && !feof(stdin)) {
        int c;
        while ((c = getchar()) != '\n' && c != EOF);
        return 0;
    }

    buffer[strcspn(buffer, "\n")] = '\0';
    return 1;
}

int ask_confirmation(void) {
    char answer[16];

    while (1) {
        if (!read_input(
            "Is this correct? (yay or nay)\n> ",
            answer,
            sizeof(answer)
        ))
            return -1;

        if (strcmp(answer, "yay") == 0)
            return 1;

        if (strcmp(answer, "nay") == 0)
            return 0;

        printf("Please answer 'yay' or 'nay'.\n");
    }
}

int create_game_directory(
    const char *base_path,
    const char *game_name
) {
    char full_path[PATH_BUFFER_SIZE];

    int length = snprintf(
        full_path,
        sizeof(full_path),
        "%s/%s",
        base_path,
        game_name
    );

    if (length < 0 || (size_t)length >= sizeof(full_path)) {
        fprintf(stderr, "Game path is too long.\n");
        return 0;
    }

    if (mkdir(full_path, 0755) != 0) {
        perror("Failed to create game directory");
        return 0;
    }

    printf("Game directory created at: %s\n", full_path);
    return 1;
}

/**
 * Creates the .omni-engine directory in the project folder to hold all files and data for the program.
 * This function should be called after the project directory has been created.
 * the path would be /home/user/MyGame/.omni-engine
 */
int create_omni_engine_dir(const char *base_path)
{
    char omni_engine_path[PATH_BUFFER_SIZE];

    int length = snprintf(
        omni_engine_path,
        sizeof(omni_engine_path),
        "%s/.omni-engine",
        base_path
    );

    if (length < 0 || (size_t)length >= sizeof(omni_engine_path)) {
        fprintf(stderr, "Omni-Engine path is too long.\n");
        return 0;
    }

    if (mkdir(omni_engine_path, 0755) != 0) {
        if (errno != EEXIST) {
            perror("Failed to create .omni-engine directory");
            return 0;
        }
    } else {
        printf(".omni-engine directory created at: %s\n", omni_engine_path);
    }
    return 1;
}

int main(int argc, char *argv[]) {
    printf("Hello, welcome to Omni-Engine!\n");
    printf(
        "Omni-Engine is a game engine that allows you "
        "to create games using BYTEIX-BASIC.\n"
    );

    char path[PATH_BUFFER_SIZE];
    char game_name[INPUT_BUFFER_SIZE];

    if (!read_input(
        "Where would you like to create your game?\nPath: ",
        path,
        sizeof(path)
    )) {
        fprintf(stderr, "Failed to read path.\n");
        return 1;
    }

    if (!read_input(
        "What would you like to name your game directory?\nGame Name: ",
        game_name,
        sizeof(game_name)
    )) {
        fprintf(stderr, "Failed to read game name.\n");
        return 1;
    }

    if (path[0] == '\0' || game_name[0] == '\0') {
        fprintf(stderr, "Path and game name cannot be empty.\n");
        return 1;
    }


    printf("\nYou have chosen:\n");
    printf("Location: %s\n", path);
    printf("Game name: %s\n", game_name);

    int confirmation = ask_confirmation();

    if (confirmation == -1)
        return 1;

    if (confirmation == 0) {
        printf("Game creation cancelled.\n");
        return 0;
    }

    if (!create_game_directory(path, game_name))
        return 1;

    if (!create_omni_engine_dir(path))
        return 1;

    printf("Your game project has been initialized!\n");

    return 0;
}
