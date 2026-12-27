# #h-b7856ba65dbc8dc8 Klein 直径上的平行移动

习题 #h-3f94766ce070e930（Klein 直径上的平行移动）：**2.5　直径上的平行移动。** 在 $\gamma(t)=t e_1$、$-1<t<1$ 上，令 $W(t)=a(t)e_1+b(t)$，其中 $b(t)\perp e_1$。用命题 2.2 的联络求满足 $\nabla^g_{\dot\gamma}W=0$ 的 $a(t),b(t)$，并直接检查所得向量的 Klein 长度恒定。

解答 #h-f0cc0c566facad6e（对应 @h-3f94766ce070e930）：**2.5　直径上的平行移动。** 此处 $\rho=1-t^2$，$\beta(e_1)=t/\rho$、$\beta(W)=ta(t)/\rho$。协变导数为
$$
\nabla^g_{\dot\gamma}W
=\left(a'(t)+\frac{2t}{\rho}a(t)\right)e_1+
b'(t)+\frac{t}{\rho}b(t) .
$$
令两部分为零，并以 $a(0)=a_0$、$b(0)=b_0$ 为初值，得到
$a(t)=\rho a_0$、$b(t)=\sqrt{\rho}\,b_0$。因为径向和横向在该直径上正交，Klein 范数平方为 $\rho^{-2}|a(t)|^2+\rho^{-1}|b(t)|^2=a_0^2+|b_0|^2$，与 $t$ 无关。
