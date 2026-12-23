# 第十二章　什么线性微分方程能产生完全正半群

离散迭代从一个完全正映射出发，重复作用自然保持完全正。连续时间的问题倒过来：如果先给出微分方程的生成元，怎样知道每段正时间的作用都完全正？不能直接要求生成元本身完全正，因为它描述的是与恒等映射的差，里面会有抵消项。在 Choi 矩阵里，恒等映射只占一个方向；与这个方向正交的压缩，恰能分离出真正必须为正的部分。

## 12.1 在恒等映射的零空间上取导数

设 $\mathcal L:M_n\to M_n$ 为复线性映射，考虑 $\Phi_t=e^{t\mathcal L}$（$t\ge0$）。沿用第三章的非归一化 Choi 矩阵 $C_{\mathcal L}=\sum_{a,b}E_{ab}\otimes\mathcal L(E_{ab})$。取
$$
\Omega=\sum_a e_a\otimes e_a,\qquad \omega=\frac{\Omega}{\sqrt n},\qquad
P_\perp=I-\omega\omega^*.
$$
若 $\Phi_t$ 在所有 $t\ge0$ 含幺且完全正，右导数给出 $\mathcal L(I)=0$，并表明 $\mathcal L$ 保伴随，因为所有 $\Phi_t$ 都保伴随。还因为 $C_{\operatorname{id}}=\Omega\Omega^*$，对 $v\perp\Omega$，
$$
0\le v^*C_{\Phi_t}v=t\,v^*C_{\mathcal L}v+O(t^2).
$$
除以 $t>0$ 再取 $t\downarrow0$，得到 $P_\perp C_{\mathcal L}P_\perp\ge0$。注意这不是要求 Choi 矩阵在整个空间上非负。

## 12.2 从压缩的正块拆出生成元

**定理 12.1（有限维 Lindblad 形式）。** 对复线性映射 $\mathcal L$，下列条件等价：
1. 对所有 $t\ge0$，$e^{t\mathcal L}$ 含幺且完全正。
2. $\mathcal L$ 保伴随、$\mathcal L(I)=0$、$P_\perp C_{\mathcal L}P_\perp\ge0$。
3. 存在自伴矩阵 $H$ 和有限族 $V_j$，使
   $$
   \mathcal L(A)=i[H,A]+\sum_j\left(
          V_j^*AV_j-\tfrac12 V_j^*V_j A-\tfrac12 A V_j^*V_j
       \right).
   \tag{12.1}
   $$

**证明。** 从 1 到 2 已在前一节证明。设 2 成立。保伴随等价于 Choi 矩阵自伴。从 $C_{\mathcal L}$ 去掉正块 $P_\perp C_{\mathcal L}P_\perp$，剩下的矩阵从 $\mathbb C\omega$ 与其正交补的分块看，只有首行和首列不为零。具体令
$$
v=\frac{P_\perp C_{\mathcal L}\omega+\tfrac12(\omega^*C_{\mathcal L}\omega)\omega}{\sqrt n}.
$$
则剩下的矩阵为 $v\Omega^*+\Omega v^*$。把 $v$ 写作 $(I\otimes K)\Omega$（第 $a$ 块是 $K$ 的第 $a$ 列），展开矩阵单位可见，这两个交叉项恰是 $A\mapsto KA+AK^*$ 的 Choi 矩阵。另一方面，正块自身由定理 3.6 对应一个完全正映射 $\Psi(A)=\sum_j V_j^*AV_j$。所以
$$
\mathcal L(A)=\Psi(A)+KA+AK^*,\qquad
K+K^*=-\Psi(I)=-\sum_jV_j^*V_j .
$$
令 $H=(K-K^*)/(2i)$，便得到 (12.1)。

反过来，从 3 写成 $\mathcal L=\Psi+J$，其中 $J(A)=KA+AK^*$、$K=iH-\frac12\sum_jV_j^*V_j$。当 $h\ge0$，$e^{h\Psi}$ 用指数级数写成完全正映射的非负线性组合的范数极限，因 Choi 正锥闭，故完全正。$e^{hJ}(A)=e^{hK}Ae^{hK^*}$ 也完全正；此式可通过求导并比较初值验证。取 $h=t/N$，指数级数给
$$
\|e^{h\Psi}e^{hJ}-e^{h\mathcal L}\|\le C h^2
$$
对小 $h$ 成立。用两个 $N$ 次幂相减的望远镜展开，每段乘积范数可由 $e^{t(\|\Psi\|+\|J\|)}$ 等固定常数控制，因此两 $N$ 次幂之差至多 $C_t N h^2$，趋于零。故 $e^{t\mathcal L}$ 是完全正映射 $(e^{h\Psi}e^{hJ})^N$ 的极限，仍完全正。又 (12.1) 在 $I$ 处为零，因而指数映射固定 $I$。三条件等价。$\square$

这里使用的是作用在观测量的含幺约定；若改为演化密度矩阵，按第三章取迹对偶即得到保迹半群，并不要求 (12.1) 自己保迹。

**例 12.2。** 取 $H=0$、$V=\sqrt\gamma\,\operatorname{diag}(1,-1)$，其中 $\gamma\ge0$。此时对角元的生成元为零，非对角矩阵单位是特征值 $-2\gamma$ 的特征向量。因此对角元始终不变，非对角元在时刻 $t$ 恰乘 $e^{-2\gamma t}$。

## 习题

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 若 $\mathcal L(A)=i[H,A]$ 且 $H=H^*$，求 $e^{t\mathcal L}(A)$，直接证明这些映射既含幺、完全正又保迹。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 对例 12.2 求生成元的压缩 Choi 块 $P_\perp C_{\mathcal L}P_\perp$ 的秩与非零特征值，分别考虑 $\gamma=0$ 和 $\gamma>0$。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 在 $M_2$ 取 $H=0$、$V=\sqrt\gamma\, E_{12}$，其中 $\gamma>0$。逐个求 $\mathcal L(E_{ab})$，算出 $e^{t\mathcal L}(E_{11})$，并判断这族含幺映射是否保普通迹。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 证明 (12.1) 中所需最少的 $V_j$ 项数为 $\operatorname{rank}(P_\perp C_{\mathcal L}P_\perp)$，而且能取用相同数目的迹零矩阵。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 证明任意生成元 (12.1) 满足
$$
\mathcal L(A^*A)-\mathcal L(A^*)A-A^*\mathcal L(A)
   =\sum_j [V_j,A]^*[V_j,A].
$$
给出何时取零的充要条件。

</div>

[查看本章题解](SOLUTIONS.md#第十二章)
