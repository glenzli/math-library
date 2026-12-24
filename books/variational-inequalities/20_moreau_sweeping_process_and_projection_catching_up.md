# 第二十章　约束一直在移动，逐步投影会收敛到什么

把一颗点放进缓慢移动的凸区域。它仍在里面时保持原位，只在边界扫过来的时候才被挪动。这不是每一刻拿初始点重新投影：两条先后不同的移动路线即使最后停在同一个区域，也可能把点带到不同的位置。要从逐帧投影得到连续运动，关键是直接比较两套不同的时间划分，并看它们在边界不完全重合时能多分开多少。

## 20.1 移动约束与追赶投影

设 $C(t)\subseteq\mathbb R^d$（$0\le t\le T$）是非空闭凸集，且对某个 $L\ge0$，
$$
 d_H(C(t),C(s))\le L|t-s|.
 \tag{20.1}
$$
$d_H$ 是 Hausdorff 距离，即从每侧遍历点到另一侧取距离的两个上确界中较大的一个。允许集合无界，但 (20.1) 要求这些集彼此的 Hausdorff 距离有限。写 $P_C$ 为欧氏正交投影；对 $x\in C$，外法向锥为
$$
 N_C(x)=\{v:\langle v,z-x\rangle\le0\ \text{对所有 }z\in C\}.
$$
第二章的投影最优性给 $x=P_C(y)$ 当且仅当 $y-x\in N_C(x)$。给定 $x_0\in C(0)$，要求解的是 Moreau 扫掠过程
$$
 x(0)=x_0,\qquad x(t)\in C(t),\qquad
 -\dot x(t)\in N_{C(t)}(x(t))\quad\text{几乎处处}.
 \tag{20.2}
$$
这里要求 $x$ 绝对连续。在凸集内部，法向锥只有零，因此确实没有运动。这个抽象问题源于 Moreau 的 [Evolution problem associated with a moving convex set in a Hilbert space](https://doi.org/10.1016/0022-0396%2877%2990085-7)；以下只处理满足 (20.1) 的有限维情形。

给定划分 $\pi:0=t_0<t_1<\cdots<t_n=T$，令 $h$ 为最大步长，逐步取
$$
 x_{i+1}=P_{C(t_{i+1})}x_i .
 \tag{20.3}
$$
因为 $x_i\in C(t_i)$，每步长度至多为 $L(t_{i+1}-t_i)$。记 $X_\pi$ 为节点之间的折线，$Z_\pi(t)=x_{i+1}$ 为每步右端点，$t_\pi^+(t)=t_{i+1}$。那么 $\|\dot X_\pi\|\le L$，且 $\|Z_\pi-X_\pi\|\le Lh$；对几乎所有 $t$，
$$
 \langle\dot X_\pi(t), Z_\pi(t)-z\rangle\le0
 \qquad(z\in C(t_\pi^+(t))).
 \tag{20.4}
$$
不等式的负号反映的是点朝约束内部追赶，而不是沿外法向离开它。

## 20.2 两套网格的误差只来自约束错位

**引理 20.1（双网格比较）。** 对从同一初值出发的任意两套划分 $\pi,\rho$，最大步长分别为 $h,g$，有
$$
 \sup_{0\le t\le T}\|X_\pi(t)-X_\rho(t)\|^2
   \le 8L^2T(h+g).
 \tag{20.5}
$$

**证明。** 在任一非节点时刻，$Z_\rho(t)\in C(t_\rho^+(t))$，它与 $C(t_\pi^+(t))$ 的距离至多 $L(h+g)$。将它投影到后一集合，记所得点为 $z$。由 (20.4) 以及速度界，
$$
 \langle\dot X_\pi,Z_\pi-Z_\rho\rangle
 =\langle\dot X_\pi,Z_\pi-z\rangle
  +\langle\dot X_\pi,z-Z_\rho\rangle
 \le L^2(h+g).
$$
交换两套划分，再相加，得 $\langle\dot X_\pi-\dot X_\rho,Z_\pi-Z_\rho\rangle\le 2L^2(h+g)$。将两端点换回各自折线时，距离误差至多 $L(h+g)$，而速度差至多 $2L$，另增至多 $2L^2(h+g)$。由此
$$
 \frac12\frac{d}{dt}\|X_\pi-X_\rho\|^2\le4L^2(h+g).
$$
从两曲线初值相同处积分得到 (20.5)。

## 20.3 极限满足法向条件，且不依赖划分

**定理 20.2（存在、唯一性和投影误差）。** 若 (20.1) 成立，则 (20.2) 有唯一解 $x$，它是 $L$-Lipschitz 的；对任意划分，
$$
 \sup_{0\le t\le T}\|X_\pi(t)-x(t)\|\le \sqrt{8}\,L\sqrt{Th}.
 \tag{20.6}
$$

**证明。** 从 (20.5) 知最大步长趋于零时所有折线一致趋于同一个 $L$-Lipschitz 的 $x$。对任意时刻，$X_\pi$ 到 $C(t)$ 的距离不超过 $\|X_\pi-Z_\pi\|+d_H(C(t_\pi^+),C(t))\le 2Lh$，所以极限可行。固定 $\pi$，让另一个步长 $g$ 趋零，(20.5) 给 (20.6)。

验证法向条件时，不能把离散时刻的法向量直接当成当前集的法向量。固定向量 $w$，令 $v(t)=P_{C(t)}w$。当 $t_n\to t$，到 $C(t_n)$ 的距离趋于到 $C(t)$ 的距离，投影点有界，且任意聚点属于 $C(t)$ 并达到最短距离；由投影唯一性，$v$ 连续。因此 $v_\pi(t)=P_{C(t_\pi^+)}w$ 一致趋于 $v(t)$。$\dot X_\pi$ 在 $L^2([0,T];\mathbb R^d)$ 中有界，取弱收敛子列，和一致收敛做分部积分可知弱极限是 $\dot x$。把 (20.4) 对非负光滑测试函数积分，以 $z=v_\pi(t)$ 代入，使用 $Z_\pi-v_\pi$ 的一致收敛，得
$$
 \langle\dot x(t),x(t)-P_{C(t)}w\rangle\le0
 \quad\text{几乎处处}.
$$
先同时对所有 $w\in\mathbb Q^d$ 取共同的满测集，再用投影的连续性让这些 $w$ 逼近 $C(t)$ 的任意 $z$，得到 (20.2)。

若 $x,y$ 均是同一移动约束下的解，将 $y(t)$ 放进 $x$ 的法向不等式，反之亦然，相加给 $\frac12(\|x-y\|^2)'\le0$。所以同初值的解相同，不同初值的解也不会比初始时离得更远。

## 20.4 习题

<div data-mb-exercise="ch20-ex01">

**20.1** 对 $C(t)=\{z\in\mathbb R^d:z_1\ge a(t)\}$，其中 $a$ 为 Lipschitz 函数，由节点投影求 $x_1(t)$，并说明 $a$ 回落时为何不能反向把 $x_1$ 拉回来。

</div>

<div data-mb-exercise="ch20-ex02">

**20.2** 设 $V\subseteq\mathbb R^d$ 为固定线性子空间，$C(t)=b(t)+V$，其中 $b$ 为 Lipschitz 向量函数。求解 (20.2)，并验证每个离散节点都给出该解的真值。

</div>

<div data-mb-exercise="ch20-ex03">

**20.3** 两族约束 $C(t),D(t)$ 分别有 Hausdorff Lipschitz 常数 $L_C,L_D$；设 $\sup_t d_H(C(t),D(t))\le\epsilon$。证明对应解满足
$$
 \|x(t)-y(t)\|^2\le\|x(0)-y(0)\|^2+2\epsilon(L_C+L_D)t.
$$

</div>

<div data-mb-exercise="ch20-ex04">

**20.4** 固定非空闭凸集 $C$，证明 $d_H(C+u,C+v)\le\|u-v\|$。证明当 $C$ 是闭球时取等；若 $C$ 是直线，说明右侧非零而左侧为零怎样发生。

</div>

<div data-mb-exercise="ch20-ex05">

**20.5** 考虑一维约束：$t<1$ 时 $C(t)=[-1,0]$，$t\ge1$ 时 $C(t)=[1,2]$，且 $x_0=0$。证明不存在满足处处可行的连续曲线，并解释离散追赶的哪一个估计在跨过跳点时无法保持。

</div>

[查看习题解答](SOLUTIONS.md#第二十章)
