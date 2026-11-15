// main.cpp

#include <stdio.h>
#include <string.h>
#include "raylib.h"
#include "SDL2/SDL.h"
#include "omni-lib.h"


// Engine GUI
int main(int argc, char* argv[])
{
    // Initialize library (SDL2)
    if (SDL_Init(SDL_INIT_VIDEO) < 0)
    {
        printf("SDL could not initialize! SDL_Error: %s\n", SDL_GetError());
        return 1;
    }

    // Initialize a window (SDL2)
    SDL_Window* window = SDL_CreateWindow("Omni-Engine",
                                          SDL_WINDOWPOS_UNDEFINED,
                                          SDL_WINDOWPOS_UNDEFINED,
                                          800,
                                          600,
                                          SDL_WINDOW_SHOWN);
    if (!window)
    {
        printf("Window could not be created! SDL_Error: %s\n", SDL_GetError());
        SDL_Quit();
        return 1;
    }

    // Main loop
    bool quit = false;
    SDL_Event e;
    while (!quit)
    {
        while (SDL_PollEvent(&e))
        {
            if (e.type == SDL_QUIT)
            {
                quit = true;
            }
        }
    }

    // Clean up
    SDL_DestroyWindow(window);
    SDL_Quit();
    return 0;
}