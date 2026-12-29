# #h-b13d16e66b17c5ab 部分耦合和有界 Lipschitz 测试的极值

命题 #h-5707796f69fbfaaf（紧载集上两个极值的可达性）：令 $T=\mu-\nu$，其中 $\mu,\nu$ 是共同紧集 $K\subseteq\mathbb R^d$ 上的有限正 Radon 测度，记 $A=\mu(K),B=\nu(K)$。无需假定二者互不相交。取 $\lambda>0$，沿用[第三十四章](34_atomic_flat_norm_and_partial_transport.md)的 $\mathcal F_\lambda$。称 $K\times K$ 上的正测度 $\pi$ 为部分耦合，若两份边缘 $\pi_1,\pi_2$ 分别被 $\mu,\nu$ 支配，即 $\mu-\pi_1,\nu-\pi_2$ 非负。用 $z=\pi(K\times K)$ 表示其总质量，定义
$$
C_\lambda(\pi)= A+B-2z+\lambda\int_{K\times K}|x-y|\,d\pi(x,y).
\tag{35.1}
$$

最优部分耦合存在。

在全空间的实值函数 $\varphi:\mathbb R^d\to\mathbb R$ 中，要求每点 $|\varphi(x)|\leq 1$ 且 $\operatorname{Lip}(\varphi)\leq\lambda$。$T(\varphi)=\int_K\varphi\,d\mu-\int_K\varphi\,d\nu$ 在这一类上取得最大值。

$K$ 上的测试函数族一致有界、一致连续且在一致范数下闭，故紧；任一满足条件的 $K$ 上函数经 Lipschitz 延拓再截断即可延到全空间。于是这里的上确界也能取到。
