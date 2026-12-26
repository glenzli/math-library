# 第三章　用同一张网格传递载荷时，误差怎样进入代价

一条近似位移曲线可以画得很准，却还不能告诉我们每一种载荷会被算错多少。优化时载荷随控制而变，伴随计算又要把整条位移偏差当作新的载荷。于是需要比较两种从载荷到位移的算子，给出一个能同时作用在所有输入上的误差界。本章先把连续与离散状态之间的差写成两份能量误差的配对，再从这个恒等式读出二阶精度。最后用一条在每个网格节点取零的波形，检查这个阶数能否改进。

## 3.1 把状态方程放进分段直线空间

沿用[第一章](01_weak_elliptic_state_and_optimal_control.md)的 $H,V,c,\mathfrak a,S$，记 $\|v\|_{\mathfrak a}=\sqrt{\mathfrak a(v,v)}$。取任意分割 $0=x_0<x_1<\cdots<x_N=1$，记各单元长度为 $h_j=x_{j+1}-x_j$，最大长度为 $h=\max_{0\leq j<N}h_j$。令 $V_h\subset V$ 由在各单元仿射且全区间连续的零端点函数组成。给定 $w\in H$，定义 $S_hw\in V_h$ 满足

$$
\mathfrak a(S_hw,v_h)=(w,v_h)_H\qquad(v_h\in V_h).
$$

这里所有积分均取精确值。$\mathfrak a$ 在有限维 $V_h$ 中是内积，Riesz 表示给出唯一的 $S_hw$，也涵盖 $V_h=\{0\}$ 的网格。它对 $w$ 线性。取 $v_h=S_hw$，由 $\|v_h\|_H\leq\|v_h\|_{\mathfrak a}$ 得 $\|S_hw\|_H\leq\|S_hw\|_{\mathfrak a}\leq\|w\|_H$。对 $S$ 作同一测试可得相同的能量范数界。交换两个载荷的测试函数，有

$$
(w,S_hz)_H=\mathfrak a(S_hw,S_hz)=(S_hw,z)_H .
$$

取 $z=w$ 可见 $S_h:H\to H$ 自伴且非负。

**命题 3.1（两份能量误差给出一个算子配对）。** 记 $e_w=Sw-S_hw$。对所有 $w,z\in H$，

$$
\|e_w\|_{\mathfrak a}=\min_{v_h\in V_h}\|Sw-v_h\|_{\mathfrak a},\qquad
(w,(S-S_h)z)_H=\mathfrak a(e_w,e_z).
$$

特别地，$S-S_h$ 是有界自伴非负算子。

**证明。** 连续、离散方程相减给出 Galerkin 正交性 $\mathfrak a(e_w,v_h)=0$ 对所有 $v_h\in V_h$ 成立。在 $Sw-v_h=e_w+(S_hw-v_h)$ 中，能量范数平方因此分成两项，并在 $v_h=S_hw$ 处最小。连续方程和离散方程分别给出 $(w,Sz)_H=\mathfrak a(Sw,Sz)$ 与 $(w,S_hz)_H=\mathfrak a(S_hw,S_hz)$。在前一个能量配对中写 $Sw=S_hw+e_w$、$Sz=S_hz+e_z$。正交性消去两个交叉项，相减后只剩 $\mathfrak a(e_w,e_z)$。取 $z=w$ 即得非负性，自伴性由 $S,S_h$ 各自自伴得到。

## 3.2 只用网格最大长度的算子界

设 $y=Sw$。第一章的格林核部分已经求出了 $c=0$ 时任意 $H$ 载荷的解。将它应用到载荷 $w-cy\in H$，就得到 $y'$ 有绝对连续代表，且 $y''=cy-w$ 几乎处处。具体地说，纯 Poisson 解与 $y$ 满足相同的等式 $\int y'v'=(w-cy,v)_H$ 及零端点，两者之差用自身测试便为零。因此

$$
\|y''\|_H\leq(1+\|c\|_\infty)\|w\|_H .
$$

记 $I_hy\in V_h$ 为在各节点取 $y$ 的值的插值。每个单元 $E_j=(x_j,x_{j+1})$ 上，$(I_hy)'$ 是 $y'$ 在该单元的平均值。由绝对连续性，对每个 $s,t\in[x_j,x_{j+1}]$ 有

$$
|y'(s)-y'(t)|\leq\sqrt{h_j}\|y''\|_{L^2(E_j)} .
$$

对 $t$ 取平均，再对 $s$ 积分平方，得 $\|(y-I_hy)'\|_{L^2(E_j)}\leq h_j\|y''\|_{L^2(E_j)}$。逐段平方相加给出 $\|(y-I_hy)'\|_H\leq h\|y''\|_H$。

**定理 3.2（能量误差和状态算子的二阶误差）。** 令 $B=(1+\|c\|_\infty)^{3/2}$，则对任意上述网格及 $w\in H$，

$$
\|Sw-S_hw\|_{\mathfrak a}\leq Bh\|w\|_H,\qquad
\|S-S_h\|_{H\to H}\leq B^2h^2 .
$$

**证明。** 对于 $v=y-I_hy\in V$，有 $\|v\|_{\mathfrak a}\leq\sqrt{1+\|c\|_\infty}\|v'\|_H$。用插值误差和 $y''$ 的界，再用能量最优逼近，得到第一条。由命题 3.1 和 Cauchy–Schwarz，

$$
|(w,(S-S_h)z)_H|\leq\|e_w\|_{\mathfrak a}\,\|e_z\|_{\mathfrak a}
\leq B^2h^2\|w\|_H\|z\|_H .
$$

对 $\|w\|_H\leq1$ 取上确界，再对 $\|z\|_H\leq1$ 取上确界，得到第二条。这里两个一阶误差相乘，每份都对其对应载荷一致，因而得到算子范数中的二阶误差。

## 3.3 一条完全漏过所有节点的波形

取 $c=0$。在每个单元上，$v_h'$ 为常数，而 $(Sw-I_hSw)'$ 的积分为零。所以 $I_hSw$ 满足 Galerkin 正交性，唯一性给出 $S_hw=I_hSw$。特别地，在均匀网格 $x_j=j/N$ 上取 $w(x)=\sin(N\pi x)$，则

$$
Sw=(N\pi)^{-2}w,\qquad S_hw=0 .
$$

第一式由两端零值与 $-(Sw)''=w$ 验证，第二式因为 $Sw$ 在各节点为零。这一族载荷给出 $\|S-S_h\|_{H\to H}\geq h^2/\pi^2$，说明定理 3.2 对所有载荷统一给出的二阶量级不能提高。这里的测试载荷随网格改变。

## 习题

<div data-mb-exercise="elliptic-control-03-01">

**3.1** 取 $c=0$，网格只有一个内点 $1/2$。设 $\varphi$ 是在内点取一、在端点取零的分段仿射函数。写出 $S_hw$ 关于 $(w,\varphi)_H$ 的公式，求 $w=1$ 时的离散状态，以及 $S_h:H\to H$ 的唯一非零特征值。

</div>

<div data-mb-exercise="elliptic-control-03-02">

**3.2** 设一个网格由另一个网格细化而来，对应状态算子记为 $S_{\mathrm{fine}},S_{\mathrm{coarse}}$。证明对每个 $w\in H$ 有

$$
(w,(S_{\mathrm{fine}}-S_{\mathrm{coarse}})w)_H
=\|S_{\mathrm{fine}}w-S_{\mathrm{coarse}}w\|_{\mathfrak a}^2 .
$$

</div>

<div data-mb-exercise="elliptic-control-03-03">

**3.3** 取 $c=0,w=1$，允许各单元长度不同。求每段上的误差 $Sw-S_hw$，并证明 $\|Sw-S_hw\|_{\mathfrak a}^2=\sum_j h_j^3/12$、$\|Sw-S_hw\|_H^2=\sum_j h_j^5/120$。

</div>

<div data-mb-exercise="elliptic-control-03-04">

**3.4** 在同一网格上取两个有界非负零阶系数 $c_1,c_2$，相应状态算子记为 $S_{h,1},S_{h,2}$。证明 $\|S_{h,1}-S_{h,2}\|_{H\to H}\leq\|c_1-c_2\|_\infty$。

</div>

<div data-mb-exercise="elliptic-control-03-05">

**3.5** 在 $c=0$ 时，证明误差 $Sw-S_hw$ 在每一单元 $(x_j,x_{j+1})$ 上都是载荷 $w|_{(x_j,x_{j+1})}$ 的零端点 Poisson 解。由此推导 $\|Sw-S_hw\|_{L^2(x_j,x_{j+1})}\leq h_j^2\|w\|_{L^2(x_j,x_{j+1})}$，并说明载荷若在某个单元恒为零，该单元上的状态无误差。

</div>
