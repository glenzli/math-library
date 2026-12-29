# #h-bbcb680aa6173cf2 Riesz 能量与 Hausdorff 维数

以下 $d\ge1$、$t>0$，测度都指 $\mathbb R^d$ 上有限非负的 Borel 测度。

## #h-f960e29963f7d917 Riesz 核、势与能量

定义（Riesz 核、势与能量）：对测度 $\mu$，定义
$$
I_t(\mu)=\int_{\mathbb R^d}\int_{\mathbb R^d}|x-y|^{-t}\,d\mu(y)\,d\mu(x).
\tag{7.1}
$$
当 $x=y$ 时，核取 $+\infty$。非负性使二重积分允许取无穷，没有条件收敛或积分次序的问题。还记
$$
U_t^\mu(x)=\int_{\mathbb R^d}|x-y|^{-t}\,d\mu(y),
$$
它是由非负可测核积分所得的 Borel 函数。若 $\mu$ 有正质量的原子，则该原子与自身的点对已使能量为无穷；没有原子只排除了这种单独的障碍，并不自动保证能量有限。

命题 #h-0246f8ade218c7e8（有限能量的测度与维数下界）：设 $E\subseteq\mathbb R^d$ 为 Borel 集，$\mu$ 为集中在 $E$ 上的有限非零测度。若 $I_t(\mu)<\infty$，则 $\mathcal H^t(E)>0$，因而 $\dim_H E\ge t$。

**证明。** $\int U_t^\mu\,d\mu=I_t(\mu)<\infty$，故 $U_t^\mu$ 在 $\mu$ 几乎处处有限。存在有限常数 $L>0$，使 $A=\{x\in E:U_t^\mu(x)\le L\}$ 具有正质量。对每个 $z\in A$ 和 $r>0$，因为核在闭球 $\overline B(z,r)$ 内至少为 $r^{-t}$，有 $\mu(\overline B(z,r))\le Lr^t$。

令 $\nu$ 为 $\mu$ 在 $A$ 上的限制。对任意球 $\overline B(x,r)$，若它与 $A$ 不交，则其 $\nu$ 质量为零；否则从交中取 $z$，由三角不等式 $\overline B(x,r)\subseteq\overline B(z,2r)$。于是 $\nu(\overline B(x,r))\le L(2r)^t$，可用命题 6.2 得到 $\mathcal H^t(E)>0$。取子集这一步是必要的：能量的积分有限，首先只控制了绝大多数点的势，而不是给出每个球心统一的势上界。
