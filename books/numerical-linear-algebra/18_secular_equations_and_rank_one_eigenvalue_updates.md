# 第十八章　加一条弹簧后，怎样从旧频谱读出新频谱

装在固定支架上的一排小振子，原先各有可辨识的振动频率。添一条只感受某个相对位移的弹簧，其刚度在模态坐标下只增加一个秩一矩阵；新频率却一般不等于旧频率逐项加同一个量。可以先问一个更具体的问题：旧特征值之间，各有几个新特征值？然后再问，哪一些旧模态为什么原封不动。这个计数将决定下一章怎样把两段三对角矩阵的频谱可靠地合并。

## 18.1　行列式把矩阵问题变成一条有极点的曲线

记 $D=\operatorname{diag}(d_1,\dots,d_n)$，$S=D+\rho zz^\mathsf T$，其中 $z\in\mathbb R^n$、$\rho>0$；本节先假设 $d_1<\cdots<d_n$、$z_i\ne0$。数值例子只讨论精确运算；矩阵记号和实对称谱定理沿用[第七章](07_symmetric_eigenvalues_and_sturm_bisection.md)。对于 $\lambda\notin\{d_1,\dots,d_n\}$，定义世俗函数（secular function）
$$
f(\lambda)=1+\rho\sum_{i=1}^n\frac{z_i^2}{d_i-\lambda}.
\tag{18.1}
$$

**定理 18.1（秩一频谱的严格交错）。** $S$ 的全部特征值 $\lambda_1<\cdots<\lambda_n$ 都是单根，满足
$$
d_i<\lambda_i<d_{i+1}\quad(1\le i<n),\qquad
d_n<\lambda_n\le d_n+\rho\|z\|_2^2.
\tag{18.2}
$$
在上述各区间内，$\lambda_i$ 恰为 $f$ 的唯一零点。

**证明。** 对列做多线性展开得 $\det(I+uv^\mathsf T)=1+v^\mathsf T u$：选中两列或更多更新项时这些列均是 $u$ 的倍数，故该项为零；只更新第 $i$ 列贡献 $u_iv_i$。对 $D-\lambda I$ 提因子，从而
$$
\det(S-\lambda I)=\prod_i(d_i-\lambda)f(\lambda).
\tag{18.3}
$$
乘开后两侧均为多项式，故在极点处也可用乘开结果；代 $\lambda=d_i$ 得 $\rho z_i^2\prod_{j\ne i}(d_j-d_i)\ne0$。在没有极点的区间上 $f'(\lambda)=\rho\sum_i z_i^2/(d_i-\lambda)^2>0$。每个有限间隙左端极限为负无穷，右端为正无穷；最右区间也是从负无穷开始，向右趋于 $1$。各有一个单根，已数满 $n$ 个。最后对任意单位向量 $x$，有 $x^\mathsf TSx\le d_n+\rho\|z\|_2^2$，取最大特征向量即得最右上界。

例如 $D=\operatorname{diag}(0,2)$、$\rho=1$、$z=(1,1)^\mathsf T$，(18.3) 化为 $\lambda^2-4\lambda+2$，根为 $2-\sqrt2$ 和 $2+\sqrt2$。第一根只在 $(0,2)$ 内找，第二根在 $(2,4]$ 内找，不必在两个极点之间盲试初值。若 $\rho<0$，应用定理于 $-S=(-D)+(-\rho)zz^\mathsf T$ 再翻回原顺序。若 $\rho=0$，则没有更新。

## 18.2　重极点和零分量先做消去

**命题 18.2（特征空间内的精确消去）。** 将 $D$ 的坐标按相同对角值 $\theta$ 分组，记在该组上的正交投影为 $P_\theta$，组大小 $m_\theta$，$g_\theta=\|P_\theta z\|_2$。若 $g_\theta=0$，全组都是 $S$ 对应 $\theta$ 的特征向量；若 $g_\theta>0$，组内垂直于 $P_\theta z$ 的 $m_\theta-1$ 维子空间不变。剩余矩阵是由所有 $g_\theta>0$ 的组构成的 $\operatorname{diag}(\theta)+\rho gg^\mathsf T$，可以用定理 18.1。

**证明。** 对组内 $w\perp P_\theta z$，有 $z^\mathsf Tw=0$，从而 $Sw=Dw=\theta w$。每个活跃组只保留 $\xi_\theta=P_\theta z/g_\theta$。这些单位向量相互正交，张成 $D$ 不变的空间，并包含 $z$；在这组基中 $z$ 的分量正是 $g_\theta$，所以剩下的矩阵具有所称形式。若所有组都未活跃，答案就是原对角值及其重数。

例如 $D=\operatorname{diag}(1,1,1,4)$、$z=(3,4,0,0)^\mathsf T$。两个 $1$ 和一个 $4$ 不动，唯一活跃的新特征值是 $1+25\rho$。它可能恰好等于未活跃的 $4$，此时合并后的 $4$ 要按重数记两次。严格交错只出现在缩减后的活跃问题中，而非机械套到全部旧特征值上。

## 18.3　把求根误差变成谱和特征向量的证书

**命题 18.3（极点间的根与向量证书）。** 对不在极点的 $t$，令 $w(t)=(D-tI)^{-1}z$，则
$$
(S-tI)w(t)=z f(t),\qquad
\frac{\|(S-tI)w(t)\|_2}{\|w(t)\|_2}
=\frac{\|z\|_2\,|f(t)|}{\|w(t)\|_2}.
\tag{18.4}
$$
若一个不含极点的闭区间 $[a,b]$ 已夹住同一个零点 $\lambda$，取
$$
m_{[a,b]}=\rho\sum_i
  \frac{z_i^2}{\max\{|d_i-a|,|d_i-b|\}^2}>0,
$$
则对 $t\in[a,b]$，有 $|\lambda-t|\le |f(t)|/m_{[a,b]}$。在浮点实现中，第一项证书要求界定实际残差或上式中的全部舍入；第二项要求已认证的区间、$|f(t)|$ 上界与 $m_{[a,b]}$ 下界。

**证明。** $(D-tI)w=z$，而 $\rho z^\mathsf T w=f(t)-1$，相加得到 (18.4)。导数的各个分母在 $[a,b]$ 上不超过端点中的最大绝对距离平方，于是 $f'\ge m_{[a,b]}$。在 $\lambda$ 与 $t$ 间应用中值定理给出根的位置误差。若只知道归一化残差 $\eta$，谱展开保证有**某个**特征值距 $t$ 至多 $\eta$；若要说它是指定间隙里的那一根，仍需区分邻近谱或使用夹根证据。

作为条件核对，真根 $\lambda\ne\mu$ 的向量满足
$$
w(\lambda)^\mathsf T w(\mu)=\frac{f(\mu)-f(\lambda)}{\rho(\mu-\lambda)}=0,
$$
这里是逐项减分式得出的恒等式，不是对近似根的自动正交保证。计算中可逐间隙夹住根，以经过验证的符号缩短区间；当符号包围包含零，不能用这个点淘汰半区间。靠近已知极点时可保存 $\lambda=d_i+\tau$ 中的偏移 $\tau$，分母按 $(d_j-d_i)-\tau$ 计算，特别使 $j=i$ 项直接为 $-\tau$。这避免先把一个可见的 $\tau$ 在加法中舍入掉，但不自动解决其它误差源。

## 习题

<div data-mb-exercise="ch18-ex01">

**习题 18.1。** 取 $D=\operatorname{diag}(-1,2)$、$z=(1,2)^\mathsf T$、$\rho=1$，求新特征值；用 (18.4) 给较小的一根一个方向，并直接代入核对。

</div>

<div data-mb-exercise="ch18-ex02">

**习题 18.2。** 取 $D=\operatorname{diag}(1,1,1,4)$、$z=(3,4,0,0)^\mathsf T$，找出 $\rho>0$ 时发生重数合并的值，并给出该情形的一组正交单位特征向量。

</div>

<div data-mb-exercise="ch18-ex03">

**习题 18.3。** 取 $D=\operatorname{diag}(1,3)$、$z=(\varepsilon,1)^\mathsf T$、$\rho=1$、$0<\varepsilon\le1$。将较小的根写为 $1+\tau$，证明 $4\varepsilon^2/7\le\tau<2\varepsilon^2/3$，并求 $\tau/\varepsilon^2$ 在 $\varepsilon\downarrow0$ 时的极限。

</div>

<div data-mb-exercise="ch18-ex04">

**习题 18.4。** 对正文中 $D=\operatorname{diag}(0,2)$、$z=(1,1)^\mathsf T$ 的例子，先验证 $[1/2,3/4]$ 夹住小根。取 $t=3/5$，求 $f(t)$ 与 $m_{[a,b]}$，分别给出导数界与归一化残差界（指出各自保证的对象）。

</div>

<div data-mb-exercise="ch18-ex05">

**习题 18.5。** 取 $D=\operatorname{diag}(0,2)$、$z=(1,1)^\mathsf T$、$\rho=-1$。用翻号证明两个根所在的区间并计算它们。若改为 $z=(0,1)^\mathsf T$，举出一个负 $\rho$ 使新矩阵有重根；说明为何不能直接套严格交错。

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
