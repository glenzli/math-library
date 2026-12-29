# #h-a55d1dec64cd32ea 部分输运的正规流分解与代价上界

命题 #h-9aa12d0e5d50cb98（部分计划给出的两个上界）：令 $T=\mu-\nu$，其中 $\mu,\nu$ 是共同紧集 $K\subseteq\mathbb R^d$ 上的有限正 Radon 测度，记 $A=\mu(K),B=\nu(K)$。无需假定二者互不相交。取 $\lambda>0$，沿用[第三十四章](34_atomic_flat_norm_and_partial_transport.md)的 $\mathcal F_\lambda$。称 $K\times K$ 上的正测度 $\pi$ 为部分耦合，若两份边缘 $\pi_1,\pi_2$ 分别被 $\mu,\nu$ 支配，即 $\mu-\pi_1,\nu-\pi_2$ 非负。用 $z=\pi(K\times K)$ 表示其总质量，定义
$$
C_\lambda(\pi)= A+B-2z+\lambda\int_{K\times K}|x-y|\,d\pi(x,y).
\tag{35.1}
$$

对任一部分耦合 $\pi$，按 $d\pi(x,y)$ 加权积分从 $y$ 到 $x$ 的有向线段得到紧支正规一维流 $S_\pi$。其边界为 $\pi_1-\pi_2$，且 $\mathbf M(S_\pi)\le\int|x-y|\,d\pi$。令 $R=(\mu-\pi_1)-(\nu-\pi_2)$，则 $T=R+\partial S_\pi$，且 $\mathbf M(R)+\lambda\mathbf M(S_\pi)\le C_\lambda(\pi)$。因此 $\mathcal F_\lambda(T)\le C_\lambda(\pi)$，其中平坦范数按（34.1）在所有允许的紧支正规流分解上取下确界。

对任意全空间实函数 $\varphi$，若 $|\varphi|\le 1$ 且 $\operatorname{Lip}(\varphi)\le\lambda$，则 $T(\varphi)=\int_K\varphi\,d\mu-\int_K\varphi\,d\nu\le C_\lambda(\pi)$。
