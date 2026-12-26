# 习题解答

通量和电荷均按角度密度表示，平均取归一化角测度。环域的内边界外法向指向较小的半径，在该处取 $j_a=-U_t(0)$。

## 第一章

<div data-mb-solution="annulus-mean-potential-and-outward-flux-answer" data-mb-for="annulus-mean-potential-and-outward-flux">

**1.1** $\mu=\log(e^2)=2$，两端势差为 $3-(-1)=4$。由 (1.2)，$m(t)=3-2t$，所以 $J_a=2,J_b=-2$。平均分支的能量为 $\int_0^2 4\,dt=8$。两端同时加 $5$ 会把 $m$ 改成 $8-2t$，其导数、通量和平均能量都保持原值。

</div>

<div data-mb-solution="balanced-mean-shell-charges-answer" data-mb-for="balanced-mean-shell-charges">

**1.2** $\mu=1$，而 $\overline{q_a}=2$，故由 (1.3) 电势差为 $2$。取外部平均势为零，则

$$
u(r)=
\begin{cases}
2,&0\le r\le1,\\
2-2\log r,&1\le r\le e,\\
0,&r\ge e .
\end{cases}
$$

在 $r=1$，角电荷 $1(0-(-2))=2$。在 $r=e$，角电荷 $e(-2/e-0)=-2$。两处的势值均连续。

</div>

<div data-mb-solution="incompatible-mean-normal-data-answer" data-mb-for="incompatible-mean-normal-data">

**1.3** $J_a=1$，$J_b=-1/2$，其和是 $1/2$，不满足相容。只对外端数据修正时，应加 $-1/2$，得到新的 $j_b=-1+\sin\theta$ 与 $J_b=-1$。此时由 (1.3)，$\overline{g_a}-\overline{g_b}=\mu J_a=\mu$。

</div>

<div data-mb-solution="energy-split-with-angular-oscillations-answer" data-mb-for="energy-split-with-angular-oscillations">

**1.4** $U_t=A+B'\cos\theta+D'\sin(2\theta)$，$U_\theta=-B\sin\theta+2D\cos(2\theta)$。常量与两个非零角频率正交，频率 $1,2$ 也正交。每个正弦、余弦平方的平均是 $1/2$。所以

$$
\mathcal E_{\mathrm{ann}}(U)=\mu A^2+
\frac12\int_0^\mu\left((B')^2+B^2+(D')^2+4D^2\right)\,dt .
$$

</div>

<div data-mb-solution="minimum-energy-at-fixed-mean-difference-answer" data-mb-for="minimum-energy-at-fixed-mean-difference">

**1.5** 分解成平均 $m$ 与零平均部分 $\widetilde U$。由 (1.4) 的正交分解，能量至少为 $\int_0^\mu|m'|^2dt$。Cauchy 不等式给出

$$
|\Delta|^2=\left|\int_0^\mu m'(t)\,dt\right|^2\le \mu\int_0^\mu|m'(t)|^2dt .
$$

若能量取等，$\widetilde U$ 的两个一阶导数都必须为零，零平均又迫使 $\widetilde U=0$。Cauchy 取等要求 $m'$ 是常数，于是 $U(t,\theta)=C-\Delta t/\mu$。反过来，这个函数的能量恰为 $|\Delta|^2/\mu$。

</div>

## 第二章

<div data-mb-solution="annular-dtn-and-charge-for-one-cosine-answer" data-mb-for="annular-dtn-and-charge-for-one-cosine">

**2.1** $n=1,\mu=\log2$，所以 $\coth\mu=5/3$、$\operatorname{csch}\mu=4/3$。矩阵 (2.2) 作用在迹振幅 $(1,0)$ 上给 $(5/3,-4/3)$，即 $j_a=(5/3)\cos\theta,\ j_b=-(4/3)\cos\theta$。由 $\mathbf Q=\mathbf J+n\mathbf G$，得到 $q_a=(8/3)\cos\theta,\ q_b=-(4/3)\cos\theta$。

</div>

<div data-mb-solution="opposite-charge-mode-energy-answer" data-mb-for="opposite-charge-mode-energy">

**2.2** $\rho=1/2,n=2$，故反向向量的迹乘子为 $(1-1/4)/4=3/16$。于是 $g_a=(3/4)\cos(2\theta)$、$g_b=-(3/4)\cos(2\theta)$。按 (2.4) 对两端电荷与迹作配对，并用 $\overline{\cos^2(2\theta)}=1/2$，得能量

$$
\tfrac12\left(4\cdot\tfrac34+(-4)\cdot(-\tfrac34)\right)=3 .
$$

</div>

<div data-mb-solution="matching-endpoints-annular-and-total-energy-answer" data-mb-for="matching-endpoints-annular-and-total-energy">

**2.3** $\mathbf G_m=(G,G)^{\mathsf T}$ 是环内映射的同向特征向量，特征值为 $n\tanh(n\mu/2)$，所以环域能量为 $2n|G|^2\tanh(n\mu/2)$。圆盘和外部的每个指数解各给 $n|G|^2$，合起来使全平面能量为 $2n|G|^2[1+\tanh(n\mu/2)]$。多出的两项来自两个圆环外部区域里的场。

</div>

<div data-mb-solution="two-mode-galerkin-energy-error-answer" data-mb-for="two-mode-galerkin-energy-error">

**2.4** $n=1$ 的边界迹同向，迹乘子为 $(1+1/2)/2=3/4$。$n=2$ 的边界迹反向，迹乘子为 $(1-1/4)/4=3/16$。所以

$$
q_a=\tfrac43\cos\theta+\tfrac{16}{3}\cos(2\theta),\qquad
q_b=\tfrac43\cos\theta-\tfrac{16}{3}\cos(2\theta).
$$

只保留第一模时，两端截断电荷均为 $\tfrac43\cos\theta$。由 (2.4)–(2.5)，误差能量平方就是舍去模式的电荷与其迹配对：两个圆各给 $(16/3)\overline{\cos^2(2\theta)}=8/3$，总和 $16/3$。

</div>

<div data-mb-solution="same-sign-annular-neumann-mode-answer" data-mb-for="same-sign-annular-neumann-mode">

**2.5** $n=1$ 的同向环域外通量乘子为 $\tanh(\log2/2)=(2-1)/(2+1)=1/3$。所以两侧零平均的电势迹都是 $3\cos\theta$。两个通量密度的角平均均为零，故满足 $J_a+J_b=0$。

</div>

## 第三章

<div data-mb-solution="exact-condition-number-of-a-coupled-mode-answer" data-mb-for="exact-condition-number-of-a-coupled-mode">

**3.1** $n=2,\rho^n=1/4$，所以 $\lambda_2^+=(1+1/4)/4=5/16$、$\lambda_2^-=(1-1/4)/4=3/16$。条件数为 $5/3$。较小的电势响应来自反向电荷，即振幅向量与 $(1,-1)$ 成比例。

</div>

<div data-mb-solution="charge-amplification-for-fixed-different-traces-answer" data-mb-for="charge-amplification-for-fixed-different-traces">

**3.2** 同向端点迹对应的电荷为 $\frac{2nG}{1+e^{-n\mu}}(1,1)$，它趋于 $nG(1,1)$。反向端点迹对应的电荷为 $\frac{2nG}{1-e^{-n\mu}}(1,-1)$。由于 $(1-e^{-n\mu})/(n\mu)\to1$，将后者乘以 $\mu/2$ 后，恰得到有限极限 $G(1,-1)$。

</div>

<div data-mb-solution="growing-band-thin-annulus-error-answer" data-mb-for="growing-band-thin-annulus-error">

**3.3** 当 $N\mu=1$，(3.4) 的范数为 $1-b(1)=e^{-1}$。对有限带逆，$1/b(x)-1$ 随 $x$ 增加，故最大的系数差也在 $n=N$，其值为

$$
\frac1{b(1)}-1=\frac1{1-e^{-1}}-1=\frac1{e-1}.
$$

两个范数都保持正值，尽管 $\mu=1/N$ 趋向零。

</div>

<div data-mb-solution="whole-band-conditioning-and-rescaling-answer" data-mb-for="whole-band-conditioning-and-rescaling">

**3.4** 完整系统的最大特征值为 $\lambda_1^+=(1+1/2)/2=3/4$，最小为 $\lambda_3^-=(1-1/8)/6=7/48$，故条件数 $36/7$。第 $3$ 模单独的条件数为 $(1+1/8)/(1-1/8)=9/7$。若对每个 $n$ 两端都作 $\sqrt{2n}$ 的基底重标度，全系统最大的特征值为 $1+\rho=3/2$，最小为 $1-\rho=1/2$，得到条件数 $3$。

</div>

<div data-mb-solution="sobolev-rate-for-the-opposite-trace-limit-answer" data-mb-for="sobolev-rate-for-the-opposite-trace-limit">

**3.5** 对每个 $m\ne0$，用 (3.3) 得 $|1-b(|m|\mu)|\le |m|\mu/2$。平方后乘以 $|\widehat f(m)|^2$，再求和取平方根，便得所求不等式。对 $f=\cos\theta$，$\|f_\theta\|_2=\|f\|_2$，比值等于 $(1-b(\mu))/\mu$。它可写成 $\int_0^1(1-e^{-\mu t})/\mu\,dt$，被积函数趋于 $t$ 且介于 $0$ 和 $t$ 之间。因此极限是 $\int_0^1t\,dt=1/2$。

</div>
