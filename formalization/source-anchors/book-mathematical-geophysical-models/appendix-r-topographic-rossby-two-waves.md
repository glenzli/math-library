# #h-2a76cd10cdf8e7f0 双地形波的线性共振和 Jacobian

习题 #h-2094e1c2cce88b43（习题 17.5）。设 $U=1,\beta=5,\lambda=2,r=0$，地形为 $\cos(x+2y)+a\cos(2x+y)$。求零初值的响应，比较扰动位涡与地形的两个 Jacobian。

解答 #h-846bff5885de3053（对应 @h-2094e1c2cce88b43）。记 $\theta_1=x+2y,\theta_2=2x+y$。两模态的反演因子均为七，频率均为零，故 $\psi=-t(\sin\theta_1+2a\sin\theta_2)/7$。由 $q=-7\psi$ 得 $J(\psi,q)=0$。而 $J(\psi,h)=(3at/7)(2\cos\theta_2\sin\theta_1-\cos\theta_1\sin\theta_2)$，在 $(x,y)=(-\pi/6,\pi/3)$ 及 $at\ne0$ 时非零。
