# 第三十四章　晶体里的波前朝这里走，能量却可以流去别处

在一块均匀的各向异性固体里，给定波前的法向后，一般能找到三种小振动模式。每种模式有自己的相速，极化也不一定严格平行或垂直于波前法向。但是相速描述的是同一相位怎样移动；一小团振动把能量带向哪里，是另一个问题。本章先用第八章的声学张量算出可传播的模式，再独立从功率平衡算出能流，最后证明在无耗散、常系数的体波模型里，能量速度正是频率对波向量的梯度。

## 34.1　相速来自三个实特征值

设 $\rho>0$ 为常密度，实刚度为 $C_{ijkl}$，具有小对称性 $C_{ijkl}=C_{jikl}=C_{ijlk}$ 和大对称性 $C_{ijkl}=C_{klij}$，并在非零对称应变上正定。应变 $\varepsilon_{ij}(u)=(\partial_i u_j+\partial_j u_i)/2$，应力 $\sigma_{ij}=C_{ijkl}\varepsilon_{kl}$，运动方程为 $\rho u_{i,tt}=\partial_j\sigma_{ij}$；重复指标求和。取实平面波
$$
 u(x,t)=p\cos(k\cdot x-\omega t),\qquad
 k=|k|n\ne0,\quad \omega>0.
$$
这里 $p$ 是实振幅向量。定义两种用法相同但归一化不同的声学矩阵
$$
 B(k)_{i\ell}=C_{ij\ell m}k_j k_m,\qquad
 A(n)=B(k)/|k|^2 .
\tag{34.1}
$$
代入运动方程得到 $B(k)p=\rho\omega^2p$，因此 $A(n)$ 的特征值等于 $\rho v^2$，$v=\omega/|k|$。$A(n)$ 实对称，由第八章的正定性计算，任意 $k\ne0$ 时三个 $\omega^2$ 均正。这个特征方程也称 Christoffel 方程。

一般材料的 $A(n)n$ 未必平行于 $n$，所以不应把最快波一律画成纯纵向。在各向同性材料 $\sigma=2\mu\varepsilon+\lambda\operatorname{tr}(\varepsilon)I$ 中，
$$
 A(n)=\mu I+(\lambda+\mu)nn^{\mathsf T} ;
$$
这才保证一条严格纵波分支和一对相速相同的严格横波分支。

## 34.2　从局部功率平衡得到能流

定义能量密度和能流为
$$
 e=\tfrac12\rho |u_t|^2+\tfrac12\varepsilon:\mathbb C\varepsilon,
 \qquad J_j=-\sigma_{ij}u_{i,t}.
\tag{34.2}
$$
以 $u_t$ 乘运动方程并用乘积法则，$\sigma_{ij}\partial_j u_{i,t}=\sigma_{ij}\varepsilon_{ij,t}$，正好是弹性势能密度的导数，因此 $\partial_t e+\partial_j J_j=0$。$J\cdot n$ 是穿过法向为 $n$ 的平面的净功率密度；取它在一个周期里的平均，就能区分振动来回交换的能量和净流动。

**定理 34.1（单一实频支的能量速度）。** 若在非零 $k$ 处对应的特征值为单根，则取这条频率支的 $\nabla_k\omega$，有
$$
 \frac{\langle J_j\rangle}{\langle e\rangle}
    =\frac{p_i C_{ij\ell m}p_\ell k_m}{\rho\omega |p|^2}
    =\frac{\partial\omega}{\partial k_j}.
\tag{34.3}
$$
尖括号表示在固定位置对一个振动周期取平均。

**证明。** 用 $\varphi=k\cdot x-\omega t$，有 $u_{i,t}=\omega p_i\sin\varphi$、$\sigma_{ij}=-C_{ij\ell m}p_\ell k_m\sin\varphi$。由于 $p^{\mathsf T} B(k)p=\rho\omega^2|p|^2$，动能、弹性能的平均各为 $\rho\omega^2|p|^2/4$。平均能流为 $\omega p_i C_{ij\ell m}p_\ell k_m/2$，这是第一项的比值。

对单特征值可以在局部光滑选取单位特征向量。把特征方程对 $k_j$ 微分，再从左乘 $p^{\mathsf T}$，对称性使所有 $p$ 的导数消去。刚度的大对称性令刚度矩阵求导后缩并得到的两项相等，故
$$
 2\rho\omega\,\frac{\partial\omega}{\partial k_j}|p|^2
   =p^{\mathsf T}(\partial_{k_j}B)p
   =2p_i C_{ij\ell m}p_\ell k_m .
$$
这证明第二个等号。若特征值重复，第一项仍是给定极化的平面波能流比，但不能据此宣称存在一条唯一可微的公共频率支。

这个等式当前只用于全空间实系数、无耗散、经典线弹性的一条分支。它不依赖各向同性，不需要把波前、能流方向手动对齐。关于各向异性固体中的相速、群速和极化，可参阅 [Every 的原始分析](https://doi.org/10.1103/PhysRevB.22.1746)。

## 34.3　从相速曲面读出偏折

在可微分支上写 $\omega(k)=|k|v(n)$，沿径向和切向分别求导：
$$
  v_g=v(n)n+\nabla_{S^2}v(n),\qquad v_g\cdot n=v(n).
\tag{34.4}
$$
因此能流在波法向上的分量和相速相同，不过能流可能还有一个由方向依赖产生的切向分量。把频率固定为 $1$，波向量端点组成慢度面 $\{n/v(n)\}$；因为 $v_g=\nabla_k\omega$，能流方向与这张面正交，不一定沿从原点画出去的半径。只有相速在该方向没有一阶角度变化，式 (34.4) 中的切向分量才消失。

一个显式例子是关于 $x_3$ 轴横向各向同性的材料。在 $x_1x_3$ 平面内取波向量 $k=(k_1,0,k_3)$，位移沿 $x_2$。反射 $x_2\mapsto -x_2$ 保证这条极化与其余两个分量不混合。令相应的两种正剪切刚度为 $c_{66}=C_{2121}$、$c_{44}=C_{2323}$，反射 $x_1\mapsto -x_1$ 消去交叉项，于是
$$
 \omega^2=\frac{c_{66}k_1^2+c_{44}k_3^2}{\rho},\qquad
 v_g=\frac{(c_{66}k_1,\,0,\,c_{44}k_3)}{\rho\omega}.
\tag{34.5}
$$
这里群速向量的第二分量也为零：这条极化的频率分支在该平面两侧关于 $k_2$ 偶对称，且假定在所取方向不与其他分支相碰。取 $c_{66}=4,c_{44}=1,\rho=1$、$k=(1,0,1)$，波前法向与 $x_1$ 的夹角为 $45^\circ$，而能流与 $x_1$ 的夹角为 $\arctan(1/4)$。即使这条波的位移恰是纯横向，能量也没有沿波向量前进。

## 习题

<div data-mb-exercise="ch34-ex01">

**34.1　把各向同性变成一个特例。** 从 $\sigma=2\mu\varepsilon+\lambda\operatorname{tr}(\varepsilon)I$ 推导 $A(n)$，写出纵、横两种相速，并说明对于各自的自然分支能量速度为何与 $n$ 同向。

</div>

<div data-mb-exercise="ch34-ex02">

**34.2　平均动能和势能如何配对。** 对任意非零的平面波振幅和频率，从 (34.1) 证明在本征条件下不仅周期平均相同，动能、弹性能密度在每个时空点都相同。给出公共值。

</div>

<div data-mb-exercise="ch34-ex03">

**34.3　用一条剪切波看到能量偏向。** 对 (34.5) 中 $c_{66}=4,c_{44}=1,\rho=1$、$k=(1,0,1)$，算出相速、群速向量及 $v_g\cdot n$；再比较两种刚度相等时的情况。

</div>

<div data-mb-exercise="ch34-ex04">

**34.4　慢度曲面的法向。** 令 $\gamma(s)=n(s)/v(n(s))$，其中 $n(s)\in S^2$ 可微且 $n(0)=n$。用 (34.4) 直接算出 $v_g\cdot\gamma'(0)$，说明径向何时就是慢度面的法向。

</div>

<div data-mb-exercise="ch34-ex05">

**34.5　三条分支加起来有什么简单关系。** 在三条频率支都为单根的波向量附近，证明 $\sum_{a=1}^3\omega_a v_{g,a}=(2\rho)^{-1}\nabla_k\operatorname{tr}B(k)$；把它写成对材料刚度和波向量的显式缩并。

</div>

[查看习题解答](SOLUTIONS.md#第三十四章)
