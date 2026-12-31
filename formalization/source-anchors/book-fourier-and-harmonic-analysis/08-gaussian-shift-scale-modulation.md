# 高斯函数的平移、伸缩与调制

习题 #h-c1189eb3055a17cf。给定 $a,b\in\mathbb R$ 与 $s>0$，求 $f(x)=e^{2\pi i bx}e^{-\pi((x-a)/s)^2}$ 在约定 $\widehat f(\xi)=\int_\mathbb R f(x)e^{-2\pi i x\xi}\,dx$ 下的变换，并确定频移后相位的频率自变量。

解答 #h-5dfe4a1b8fda3f6a（对应 @h-c1189eb3055a17cf）。对 $g(x)=e^{-\pi(x/s)^2}$，高斯变换和伸缩给出 $\widehat g(\xi)=s e^{-\pi s^2\xi^2}$。平移后的变换为 $e^{-2\pi i a\xi}s e^{-\pi s^2\xi^2}$。调制把这个函数的自变量变为 $\xi-b$，因此 $\widehat f(\xi)=s e^{-2\pi i a(\xi-b)}e^{-\pi s^2(\xi-b)^2}$。
