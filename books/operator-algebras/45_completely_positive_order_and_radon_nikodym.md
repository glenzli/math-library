# 第四十五章　一个完全正映射怎样测量另一个的份额

若两份正测度之差仍是正测度，可以用密度描述其中一份占另一份的多少。对完全正映射，差不仅要在原代数上正，还要在每一阶矩阵上正。本章证明这种从属关系在最小膨胀里恰由一个正收缩表示；它不必与输入算子相等，却必须和膨胀中的整个表示交换。 由此可以分辨两种不同的不可分解性：纯性排除所有非比例的份额，极端性只排除经归一化后仍能保住单位的分解。

## 45.1　从属映射对应交换子中的正收缩

取非零含幺 $C^*$ 代数 $\mathcal A$、复 Hilbert 空间 $H$，以及[第四十四章](44_stinespring_dilation_and_multiplicative_domain.md)中的完全正映射 $\Phi:\mathcal A\to\mathcal B(H)$。写 $\Psi\le_{\mathrm{cp}}\Phi$ 表示 $\Phi-\Psi$ 完全正，此处在完全正的 $\Psi$ 之间比较。记 $(\pi,K,V)$ 为 $\Phi$ 的最小膨胀。$\pi(\mathcal A)'$ 表示所有与每个 $\pi(a)$ 交换的有界算子。

**定理 45.1（完全正映射的 Radon–Nikodym 对应）。** 映射
$$
D\longmapsto\Psi_D,\qquad
\Psi_D(a)=V^*D\pi(a)V
\tag{45.1}
$$
在 $\{D\in\pi(\mathcal A)':0\le D\le I_K\}$ 与 $\{\Psi:0\le_{\mathrm{cp}}\Psi\le_{\mathrm{cp}}\Phi\}$ 之间给出保序双射，且反向也保序。这里的保序左边用算子正序，右边用完全正序。

**证明。** 若 $D$ 是交换子中的正收缩，则连续函数演算使 $D^{1/2}$ 也与 $\pi(a)$ 交换。因此 (45.1) 可写成
$(D^{1/2}V)^*\pi(a)(D^{1/2}V)$，
由 Stinespring 表示的充分性知 $\Psi_D$ 完全正。对 $I_K-D$ 也一样，且 $\Psi_{I_K-D}=\Phi-\Psi_D$。若 $D_2-D_1\ge0$，同样写成用 $(D_2-D_1)^{1/2}V$ 压缩，得到 $\Psi_{D_1}\le_{\mathrm{cp}}\Psi_{D_2}$。

反过来，已知 $0\le_{\mathrm{cp}}\Psi\le_{\mathrm{cp}}\Phi$。在 $\mathcal A\odot H$ 上用 $\Psi$ 替代 (44.2) 中的 $\Phi$，得到半正定型 $F_\Psi$。两者对角满足
$$
0\le F_\Psi(w,w)\le\langle w,w\rangle_\Phi ,
\tag{45.2}
$$
因为对 $\Phi-\Psi$ 使用完全正性也得到半正定型。Cauchy–Schwarz 使 $F_\Psi$ 对 $\Phi$ 的零空间消失，并在稠密商空间上满足 $|F_\Psi(u,v)|\le\|u\|_K\|v\|_K$。因此它延拓到 $K$，由 Hilbert 空间的 Riesz 表示定理唯一写成 $F_\Psi(u,v)=\langle u,Dv\rangle$。对角的上下界推出 $0\le D\le I_K$。

对稠密商空间的 $u,v$，直接在代数因子上左乘可得
$$
F_\Psi(\pi(a^*)u,v)=F_\Psi(u,\pi(a)v).
$$
代入表示式，得到 $\langle u,\pi(a)Dv\rangle=\langle u,D\pi(a)v\rangle$，继而 $D$ 与 $\pi(a)$ 交换。取 $u=V\xi$、$v=\pi(a)V\eta$，便得 $\langle\xi,\Psi(a)\eta\rangle=\langle\xi,V^*D\pi(a)V\eta\rangle$。

若已由某个交换子 $D$ 表出 $\Psi$，则对 $u=\sum_i\pi(a_i)V\xi_i$、$v=\sum_j\pi(b_j)V\eta_j$，移动 $\pi(a_i)^*$ 穿过 $D$ 后有 $\langle u,Dv\rangle=\sum_{i,j}\langle\xi_i,\Psi(a_i^*b_j)\eta_j\rangle$。这些向量稠密，所以 $\Psi$ 唯一确定 $D$；若 $\Psi_{D_2}-\Psi_{D_1}$ 完全正，同一个公式给 $\langle u,(D_2-D_1)u\rangle\ge0$，由稠密性推出 $D_2-D_1\ge0$。这也证明了反向保序。$\Phi=0$ 时最小空间为零，两个区间都只有零元。

## 45.2　纯映射与凸极端点是两种问题

对非零完全正映射，若每个 $0\le_{\mathrm{cp}}\Psi\le_{\mathrm{cp}}\Phi$ 都等于 $t\Phi$（$0\le t\le1$），称 $\Phi$ 为纯的。对含幺完全正映射，另可问它是不是所有含幺完全正映射的凸集中的极端点，也就是不能写为两个不同元素的非平凡凸组合。后一问题的候选分量都必须保持单位。

**推论 45.2（纯性和极端性判据）。**

1. 非零 $\Phi$ 纯，当且仅当其最小膨胀的表示 $\pi$ 不可约，即没有非零真闭不变子空间。
2. 若 $\Phi$ 含幺，则 $\Phi$ 为含幺完全正映射凸集的极端点，当且仅当
$$
D\in\pi(\mathcal A)',\quad D=D^*,\quad V^*DV=0
\quad\Longrightarrow\quad D=0 .
\tag{45.3}
$$

**证明。** 由定理 45.1，纯性等价于交换子中所有正收缩都是标量乘单位。若表示有非零真闭不变子空间，因为 $\pi(\mathcal A)$ 对伴随封闭，正交补也不变；到该子空间的投影便是非标量正收缩。若交换子有非标量元，则其自伴实部或虚部至少一个非标量。设此自伴元为 $b$，它的谱有两点以上；否则由正规元范数公式，减去唯一谱点后范数为零。取 $\lambda$ 严格介于谱的最小与最大值之间，令 $b_+=(b-\lambda I)_+$、$b_-=(\lambda I-b)_+$。二者非零、相乘为零且仍在交换子。$b_+$ 的像闭包非零，又与 $b_-$ 的像正交，故是一个非零真闭不变子空间。反过来，若交换子只有标量，正收缩自然全是标量。由此得到第 1 项的等价。

对第 2 项，若有非零自伴的 $D$ 满足 (45.3) 的前件，选 $\varepsilon>0$ 且 $\varepsilon\|D\|<1$，则 $(I_K\pm\varepsilon D)/2$ 都在定理 45.1 的正收缩区间内。令
$$
\Phi_\pm(a)=V^*(I_K\pm\varepsilon D)\pi(a)V.
$$
它们是两个完全正映射，并且 $\Phi_\pm(1)=V^*V\pm\varepsilon V^*DV=I_H$。$\Phi_+/2$ 和 $\Phi_-/2$ 对应两个不同的正收缩，故不相同，而平均值是 $\Phi$，所以 $\Phi$ 不极端。

若 $\Phi$ 不极端，则可写成两份不同的含幺完全正映射 $\Phi_1,\Phi_2$ 的平均。这里非平凡凸组合足以得到平均：若 $\Phi=tX+(1-t)Y$，取 $0<d\le\min(t,1-t)$，两个端点取系数 $t+d$、$t-d$ 即可。由 $\Phi_1/2\le_{\mathrm{cp}}\Phi$，定理 45.1 给它一个正收缩 $D_1$。含幺性给 $V^*D_1V=I_H/2$，所以 $D_1-I_K/2$ 是 (45.3) 前件中的自伴元，且非零（否则 $\Phi_1=\Phi$，继而 $\Phi_2=\Phi$）。故 (45.3) 失败。

非零的含幺纯映射一定极端，因为其交换子只有标量，且 $V^*V=I_H$，所以 (45.3) 只允许零。反向不成立：含幺星同态以自身为最小表示并以 $V=I_H$ 作膨胀，此时 (45.3) 总成立，但这个表示可以是可约的。例如 $\mathbb C^2$ 在 $\mathbb C^2$ 上的对角表示有两条不变坐标轴。

## 习题

[查看本章题解](SOLUTIONS.md#第四十五章)

<div data-mb-exercise="ch45-ex01">

**练习 45.1（有限集合上的份额）。** 在 $\mathcal A=\mathbb C^3$ 上取 $\Phi(a)=\tfrac12 a_1+\tfrac13 a_2+\tfrac16 a_3$。求其最小膨胀与交换子，再写出所有 $0\le_{\mathrm{cp}}\Psi\le_{\mathrm{cp}}\Phi$ 的系数和对应的 $D$。若另要求 $\Psi(1)=1$，有几个选择？

</div>

<div data-mb-exercise="ch45-ex02">

**练习 45.2（一个非零 Kraus 算子）。** 取非零 $V:\mathbb C^m\to\mathbb C^n$，令 $\Phi(a)=V^*aV$，$a\in M_n(\mathbb C)$。证明恒等表示给出最小膨胀，从而所有完全正的从属映射都为 $\Phi$ 的标量倍。若 $V$ 是等距嵌入，再判断它在含幺完全正映射凸集中的极端性。

</div>

<div data-mb-exercise="ch45-ex03">

**练习 45.3（保留对角不等于极端）。** 在练习 44.2 的最小膨胀中，求 $\pi(M_2)'$ 的块矩阵形式，并给出满足 $D=D^*\ne0$、$V^*DV=0$ 的一个元。进一步把 $\Phi$ 显式写成两个不同的含幺完全正映射的平均。

</div>

<div data-mb-exercise="ch45-ex04">

**练习 45.4（同是逐点正，差未必完全正）。** 在 $M_2(\mathbb C)$ 上取 $\Phi(a)=\operatorname{Tr}(a)I_2$、$\Psi(a)=a$。证明两个映射都完全正，且 $\Phi-\Psi$ 是正映射，却不是完全正映射。由此判断能否在 $\Phi$ 的最小膨胀中以正收缩实现 $\Psi$。

</div>

<div data-mb-exercise="ch45-ex05">

**练习 45.5（检验一条非标量从属映射）。** 设 $\Phi(a_1,a_2)=\operatorname{diag}(a_1,a_2)$。取 $\Psi(a_1,a_2)=\operatorname{diag}(a_1,0)$。求对应的 $D$，验证 $\Psi\le_{\mathrm{cp}}\Phi$ 且不是标量倍，并用 (45.3) 复核 $\Phi$ 仍是含幺完全正凸集的极端点。

</div>
