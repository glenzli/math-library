# #h-403a8e4738e37d4f 零维平坦范数与部分输运

定理 #h-5ecbd85dc8dc8aa3（零维平坦范数与部分输运）：令 $T=\mu-\nu$，其中 $\mu,\nu$ 是共同紧集 $K\subseteq\mathbb R^d$ 上的有限正 Radon 测度，记 $A=\mu(K),B=\nu(K)$。无需假定二者互不相交。取 $\lambda>0$，沿用[第三十四章](34_atomic_flat_norm_and_partial_transport.md)的 $\mathcal F_\lambda$。称 $K\times K$ 上的正测度 $\pi$ 为部分耦合，若两份边缘 $\pi_1,\pi_2$ 分别被 $\mu,\nu$ 支配，即 $\mu-\pi_1,\nu-\pi_2$ 非负。用 $z=\pi(K\times K)$ 表示其总质量，定义
$$
C_\lambda(\pi)= A+B-2z+\lambda\int_{K\times K}|x-y|\,d\pi(x,y).
\tag{35.1}
$$

对任意上述测度，
$$
\mathcal F_\lambda(T)=\min_{\pi} C_\lambda(\pi)
=\max_{\substack{|\varphi|\le1\\\operatorname{Lip}(\varphi)\le\lambda}} T(\varphi).
\tag{35.2}
$$
最优部分耦合存在，且将其输运质量沿线段连接，可以构造出达到平坦范数下确界的紧支正规流分解。
