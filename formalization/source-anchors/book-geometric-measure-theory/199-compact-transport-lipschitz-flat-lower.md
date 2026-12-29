# #h-f62de81b20236270 实际平坦范数的有界 Lipschitz 测试下界

命题 #h-c19753fbe9d07b51（真实有界 Lipschitz 测试给出下界）：令 $T=\mu-\nu$，其中 $\mu,\nu$ 是共同紧集 $K\subseteq\mathbb R^d$ 上的有限正 Radon 测度，记 $A=\mu(K),B=\nu(K)$。无需假定二者互不相交。取 $\lambda>0$，沿用[第三十四章](34_atomic_flat_norm_and_partial_transport.md)的 $\mathcal F_\lambda$。称 $K\times K$ 上的正测度 $\pi$ 为部分耦合，若两份边缘 $\pi_1,\pi_2$ 分别被 $\mu,\nu$ 支配，即 $\mu-\pi_1,\nu-\pi_2$ 非负。用 $z=\pi(K\times K)$ 表示其总质量，定义
$$
C_\lambda(\pi)= A+B-2z+\lambda\int_{K\times K}|x-y|\,d\pi(x,y).
\tag{35.1}
$$

对任意全空间实函数 $\varphi$，若 $|\varphi(x)|\le1$ 且 $\operatorname{Lip}(\varphi)\le\lambda$，则
$$
T(\varphi)=\int_K\varphi\,d\mu-\int_K\varphi\,d\nu\le\mathcal F_\lambda(T).
$$
先在紧载集上保持逐点值和同一个 Lipschitz 界而取得紧支，再以非负单位核作卷积，得到满足原导数界和单位界的紧支光滑测试。对这些测试使用实际正规流的质量估计并取一致逼近极限。这里使用（34.1）的真实平坦范数。
