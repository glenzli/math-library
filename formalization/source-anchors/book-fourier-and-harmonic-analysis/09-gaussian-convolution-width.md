# 两个归一化高斯核的卷积

习题 #h-5d9608502dda03d8。令 $\varphi_s(x)=s^{-1}e^{-\pi(x/s)^2}$。对正的 $s,t$，以配方直接求 $\int_{\mathbb R}\varphi_s(x-y)\varphi_t(y)\,dy$，再分别比较此卷积和结果函数在定义 6.2 下的 Fourier 变换。

解答 #h-27c0b5fa025feea5（对应 @h-5d9608502dda03d8）。取 $\sigma=\sqrt{s^2+t^2}$，配方后有

$$
\frac{(x-y)^2}{s^2}+\frac{y^2}{t^2}=\frac{\sigma^2}{s^2t^2}\left(y-\frac{t^2}{\sigma^2}x\right)^2+\frac{x^2}{\sigma^2}.
$$

令 $u=\sigma(y-t^2x/\sigma^2)/(st)$，由单位高斯积分得到逐点卷积 $\varphi_\sigma(x)$。Fourier 卷积定理给出左侧变换 $e^{-\pi s^2\xi^2}e^{-\pi t^2\xi^2}$，右侧的变换为 $e^{-\pi\sigma^2\xi^2}$，两式由 $\sigma^2=s^2+t^2$ 相等。
