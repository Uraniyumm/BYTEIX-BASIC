# Command to compile the game engine
sudo g++ main.cpp -o main $(sdl2-config --cflags --libs) -lraylib