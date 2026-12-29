# #h-5ade9a4bea143d4f Riesz 能量的闭球计数公式

以下 $d\ge1$、$t>0$，测度都指 $\mathbb R^d$ 上有限非负的 Borel 测度。

引理 #h-cbe95b308a56d4e1（闭球计数公式与能量估计）：设 $\mu$ 如上，则
$$
I_t(\mu)=t\int_0^\infty r^{-t-1}\left[\int_{\mathbb R^d}
\mu(\overline B(x,r))\,d\mu(x)\right]\,dr .
\tag{7.2}
$$
若 $\mu$ 的总质量为 $M$，且满足 $\mu(\overline B(x,r))\le Ar^s$ 对所有 $x$ 与 $0<r\le1$ 成立，其中 $s>t$，则 $I_t(\mu)\le tAM/(s-t)+M^2$。

**证明。** 对距离 $a\ge0$，有 $a^{-t}=t\int_0^\infty r^{-t-1}\mathbf1_{\{a\le r\}}\,dr$，$a=0$ 时两边都无限。代入式（7.1）并用 Tonelli 定理，得到式（7.2）。在 $r\le1$ 时括号内不超过 $AMr^s$，积分上界为 $tAM/(s-t)$；在 $r>1$ 时括号内不超过 $M^2$，剩余积分不超过 $M^2$。
