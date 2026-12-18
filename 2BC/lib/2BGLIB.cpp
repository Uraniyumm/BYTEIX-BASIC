#include <SDL2/SDL.h>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <vector>
#include "2BGLIB.h"

static SDL_Window* window = nullptr;
static SDL_Renderer* renderer = nullptr;

// Helper to convert color names into SDL_Color
static SDL_Color parse_color(const char* color) {
    if (!color) return { 255, 255, 255, 255 };
    if (std::strcmp(color, "red") == 0)    return { 255, 0, 0, 255 };
    if (std::strcmp(color, "green") == 0)  return { 0, 255, 0, 255 };
    if (std::strcmp(color, "blue") == 0)   return { 0, 0, 255, 255 };
    if (std::strcmp(color, "yellow") == 0) return { 255, 255, 0, 255 };
    if (std::strcmp(color, "white") == 0)  return { 255, 255, 255, 255 };
    if (std::strcmp(color, "black") == 0)  return { 0, 0, 0, 255 };
    return { 255, 255, 255, 255 }; // Default white
}

static void draw_filled_circle(float cx, float cy, float radius,
                               SDL_Color color, int segments = 36) {
    if (!renderer || segments < 3) {
        return;
    }

    std::vector<SDL_Vertex> vertices;
    std::vector<int> indices;

    vertices.push_back({ { cx, cy }, color, { 0.0f, 0.0f } });

    const float pi = 3.14159265358979323846f;
    const float step = 2.0f * pi / segments;
    for (int i = 0; i <= segments; ++i) {
        float angle = i * step;
        float px = cx + radius * std::cos(angle);
        float py = cy + radius * std::sin(angle);
        vertices.push_back({ { px, py }, color, { 0.0f, 0.0f } });
    }

    for (int i = 1; i <= segments; ++i) {
        indices.push_back(0);
        indices.push_back(i);
        indices.push_back(i + 1);
    }

    SDL_RenderGeometry(renderer, nullptr, vertices.data(),
                       static_cast<int>(vertices.size()),
                       indices.data(), static_cast<int>(indices.size()));
}

// Game functions
void init_window(const char *title) {
    if (SDL_Init(SDL_INIT_VIDEO) < 0) {
        std::printf("SDL_Init Error: %s\n", SDL_GetError());
        return;
    }

    window = SDL_CreateWindow(
        title,
        SDL_WINDOWPOS_CENTERED,
        SDL_WINDOWPOS_CENTERED,
        800, 600,
        SDL_WINDOW_SHOWN
    );

    if (!window) {
        std::printf("SDL_CreateWindow Error: %s\n", SDL_GetError());
        return;
    }

    renderer = SDL_CreateRenderer(window, -1, SDL_RENDERER_ACCELERATED);
    if (!renderer) {
        std::printf("SDL_CreateRenderer Error: %s\n", SDL_GetError());
        return;
    }

    // Clear initial screen to black
    SDL_SetRenderDrawColor(renderer, 0, 0, 0, 255);
    SDL_RenderClear(renderer);
    SDL_RenderPresent(renderer);
}

void draw_shape(const char *shape, const char *color,
                const char *element_name, int x, int y) {
    if (!renderer || !shape) {
        return;
    }

    (void)element_name;
    SDL_Color c = parse_color(color);

    if (std::strcmp(shape, "rectangle") == 0) {
        SDL_Rect rect{ x, y, 100, 100 };
        SDL_SetRenderDrawColor(renderer, c.r, c.g, c.b, c.a);
        SDL_RenderFillRect(renderer, &rect);
        SDL_RenderPresent(renderer);
    } else if (std::strcmp(shape, "triangle") == 0) {
        SDL_Vertex vertices[3] = {
            { { static_cast<float>(x), static_cast<float>(y) }, c, { 0.0f, 0.0f } },
            { { static_cast<float>(x - 75), static_cast<float>(y + 300) }, c, { 0.0f, 0.0f } },
            { { static_cast<float>(x + 75), static_cast<float>(y + 300) }, c, { 0.0f, 0.0f } }
        };

        SDL_RenderGeometry(renderer, nullptr, vertices, 3, nullptr, 0);
        SDL_RenderPresent(renderer);
    } else if (std::strcmp(shape, "circle") == 0) {
        draw_filled_circle(static_cast<float>(x), static_cast<float>(y),
                           80.0f, c);
        SDL_RenderPresent(renderer);
    }
}

int main() {
    std::printf("BYTEIX-BASIC Game Library v0.0.1\n");

    // Quick test to verify the window and shapes work
    init_window("BYTEIX-BASIC");
    draw_shape("rectangle", "red", "box1", 100, 100);
    draw_shape("circle", "blue", "ball1", 400, 300);

    // Keep the window open until the user clicks the X button
    bool running = true;
    SDL_Event event;
    while (running) {
        while (SDL_PollEvent(&event)) {
            if (event.type == SDL_QUIT) {
                running = false;
            }
        }
        SDL_Delay(16); // Prevent 100% CPU usage
    }

    SDL_DestroyRenderer(renderer);
    SDL_DestroyWindow(window);
    SDL_Quit();
    return 0;
}
