# 第二十六章　紧支撑 Hamilton 流的端点作用与 Calabi 同态

两个不同的时间过程可以把每个点送到完全相同的终点。沿途的 Hamilton 函数或速度都可能不同，但在恰当的归一方式下，一个沿轨道积出来的作用函数竟然只由终点映射决定。再把这个函数对辛体积积分，就能给紧支撑 Hamilton 变换分配一个可相加的实数。本章把端点为何足够、以及体积积分里容易漏掉的维数因子一并推导。

## 26.1　从 Liouville 一形式读出端点作用

设 $M$ 是连通、非紧、无边界的 $2n$ 维辛流形，$n\ge1$。取一形式 $\lambda$ 满足 $d\lambda=\omega$。沿用[第二章](02_hamiltonian_flows_symplectic.md)的号 $\iota_{X_H}\omega=dH$；若使用[第五章](05_cotangent_lifts_canonical_form.md)的余切丛约定 $\omega=-d\theta_M$，本章的 $\lambda$ 就可取 $-\theta_M$。令 $H_t$ 为在 $0\le t\le1$ 上光滑的一族函数，假定它们的支撑同处一个紧集，记其流为 $\phi_t$、端点为 $\phi=\phi_1$。紧支撑保证流在所需时间内存在，且在同一紧集之外恒等。

**命题 26.1（作用函数由端点唯一决定）。** 置
$$
a_\phi(x)=\int_0^1 \bigl(\lambda(X_{H_t})+H_t\bigr)(\phi_t(x))\,dt .
\tag{26.1}
$$
则 $a_\phi$ 是紧支撑函数，且
$$
da_\phi=\phi^*\lambda-\lambda .
\tag{26.2}
$$
它是（26.2）的唯一紧支撑解，因而只依赖于端点 $\phi$ 和 $\lambda$，不依赖生成它的 Hamilton 路径。

**证明。** Cartan 公式给
$$
\frac{d}{dt}\phi_t^*\lambda
=\phi_t^*\mathcal L_{X_{H_t}}\lambda
=d\!\left[\bigl(\lambda(X_{H_t})+H_t\bigr)\circ\phi_t\right] .
$$
按时间积分即得（26.2）。在共同支撑之外，流恒等且被积函数处处为零，故（26.1）紧支撑。两个解之差的微分为零，连通性使它是常数；非紧空间上的紧支撑常数只能为零。这里的归一是“在支撑之外零”，不能随意改成“在某一点零”再期待其体积积分不变。

对两个这样的端点，写 $\phi\psi=\phi\circ\psi$（先做 $\psi$），由拉回合成和同一个归一可得
$$
a_{\phi\psi}=a_\phi\circ\psi+a_\psi,\qquad
a_{\phi^{-1}}=-a_\phi\circ\phi^{-1}.
\tag{26.3}
$$
确实，对第一式右边取微分，得到 $\psi^*(\phi^*\lambda-\lambda)+\psi^*\lambda-\lambda=(\phi\psi)^*\lambda-\lambda$；右边的函数仍紧支撑，故由唯一性得第一式。再用恒等映射的作用为零，得到第二式。作用函数的合成不是直接相加：第一段的作用要在第二个映射送到的位置读取。

## 26.2　辛体积积分消去合成中的换点

设 $\mu=\omega^n/n!$ 是辛体积。以 $\iota_Z\omega=\lambda$ 定义 Liouville 向量场 $Z$，由 $\mathcal L_Z\omega=d\lambda=\omega$ 可知 $\mathcal L_Z\mu=n\mu$。由于本章的 Hamilton 收缩号为正，
$$
\lambda(X_H)=\omega(Z,X_H)=-dH(Z)=-ZH .
$$

**定理 26.2（Calabi 同态）。** 在紧支撑 Hamilton 端点群上，
$$
\operatorname{Cal}(\phi)
=\int_0^1\!\int_M H_t\,\mu\,dt
=\frac{1}{n+1}\int_M a_\phi\,\mu
\tag{26.4}
$$
是良定义的实值群同态。

**证明。** 对紧支撑 $H$，有 $\operatorname{div}_\mu(HZ)=ZH+nH$，其积分为零：也可将它写成紧支撑微分形式的外微分再用 Stokes。故 $\int_M\lambda(X_H)\mu=n\int_M H\mu$。Hamilton 流保辛，因而保持 $\mu$；将（26.1）逐时积分并换变量，得到 $\int a_\phi=(n+1)\int_0^1\int H_t$。端点已决定 $a_\phi$，所以第一种定义也不依赖所选路径。将（26.3）对保持体积的 $\psi$ 积分，复合在 $a_\phi$ 里产生的换点不影响积分，因此得到 $\operatorname{Cal}(\phi\psi)=\operatorname{Cal}(\phi)+\operatorname{Cal}(\psi)$。

改变所选 $\lambda$ 也不改变 $\operatorname{Cal}$，因为（26.4）的第一项根本没有使用 $\lambda$。若具体换为 $\lambda+dF$，端点作用变为 $a_\phi+F\circ\phi-F$；新增项紧支撑，其积分为零，可对包含 $\phi$ 支撑的一个紧域换元（$\phi$ 在域外恒等，故将域映到自身）。经典公式与其他符号约定下的写法见 [Kotschick–Morita](https://arxiv.org/pdf/math/0305182)，归一因子的正负必须与 Hamilton 收缩号一并比较。

**例 26.3（圆柱上的扭转）。** 在 $T^*S^1$ 写坐标 $(\theta,p)$，$\theta$ 周期 $2\pi$，取 $\omega=d\theta\wedge dp$、$\lambda=-p\,d\theta$。若 $H(\theta,p)=h(p)$ 且 $h$ 紧支撑，流为 $(\theta+t h'(p),p)$。因此 $a_\phi=h(p)-p h'(p)$，而 $\operatorname{Cal}(\phi)=2\pi\int_\mathbb R h(p)\,dp$。直接拉回 $\lambda$ 得 $-p h''(p)\,dp$，恰是该作用函数的微分。同样，分部积分使 $\int(h-ph')\,dp=2\int h\,dp$，与（26.4）在 $n=1$ 时吻合。

## 习题

<div data-mb-exercise="ch26-ex01">

在例 26.3 的圆柱上取紧支撑光滑函数 $h$ 和常数 $c\in\mathbb R$。写出 $c h(p)$ 生成的端点映射及作用函数。若 $\int h(p)\,dp=1$，证明其 Calabi 值随 $c$ 遍历全体实数。

</div>

<div data-mb-exercise="ch26-ex02">

设 $\eta$ 为任意辛微分同胚。若 $\phi_t$ 由紧支撑 $H_t$ 生成，找出 $\eta\phi_t\eta^{-1}$ 的生成函数，从而直接验证 Calabi 值在辛共轭下不变。

</div>

<div data-mb-exercise="ch26-ex03">

设 $\phi,\psi$ 分别由支撑在不交紧集中的 Hamilton 函数族生成。证明 $a_{\phi\psi}=a_\phi+a_\psi$ 逐点成立，并解释这比一般的积分可加性多用了什么。

</div>

<div data-mb-exercise="ch26-ex04">

在圆柱上取 $H_t(\theta,p)=\sin(2\pi t)h(p)$，其中 $h$ 紧支撑且 $h'$ 不恒为零。证明这给非平凡的 Hamilton 回路，但时间一的作用及 Calabi 值都为零。

</div>

<div data-mb-exercise="ch26-ex05">

在 $\mathbb R^{2n}$ 标准辛空间上取 $\lambda=\tfrac12\sum_j(q_j\,dp_j-p_j\,dq_j)$，$I=\tfrac12\sum_j(q_j^2+p_j^2)$，令 $H=h(I)$，其中 $h$ 光滑且在大 $I$ 时为零。求端点作用，并以径向积分独立核对（26.4）的 $n+1$ 因子。

</div>
