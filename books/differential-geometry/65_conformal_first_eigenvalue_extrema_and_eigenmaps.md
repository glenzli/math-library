# 第六十五章　第一种温差要达到极大值，为什么往往需要几种模式

若首个正特征值只有一个模式，改变面积密度，让它在振幅大的地方获得更多分量，就可以从变分式里读出一阶变化。可是圆球的最优值恰好有三个模式，任何一个模式都没有独自说明它为何稳定。真正能在所有保角方向上一阶抵消的，是若干同谱函数的平方和；这种抵消还会产生一张到球面的调和映射。

## 65.1 保角变化只改变归一化型

设 $(M,g)$ 为紧连通闭光滑曲面，令 $\lambda=\lambda_1(g)>0$、$\mathcal A=\operatorname{Area}_g(M)$，用
$$
 \Lambda(g)=\lambda_1(g)\operatorname{Area}_g(M)
$$
表示不受整体尺度伸缩影响的谱量。给定任意光滑实函数 $h$，取 $g_t=e^{2t h}g$。在固定空间 $H^1(M)$ 上，Dirichlet 二次型 $a_t(u,v)=\int_M\langle\nabla u,\nabla v\rangle_{g_t}\,dA_{g_t}$ 不变，而 $L^2$ 配对 $b_t(u,v)=\int_M uv e^{2t h}\,dA_g$。因此
$$
 a'_0=0,\qquad b'_0(u,v)=2\int_M h u v\,dA_g,\qquad
 \left.\frac{d}{dt}\right|_0 \operatorname{Area}_{g_t}(M)=2\int_M h\,dA_g .
$$
第 58.1–58.2 节的多重谱分裂论证可原样用于这两个型：$a_0+b_0$ 给等价 $H^1$ 范数，$b_t$ 的 Riesz 算子因 $H^1\hookrightarrow L^2$ 紧而紧，且两型在范数下可微。不需要变化区域或边界。

令 $E$ 是 $\lambda$ 的实特征空间，维数为 $m$，以 $u_1,\ldots,u_m$ 为 $L^2(dA_g)$ 正交规范基。对 $g_t$ 的首个正谱值，其右斜率取矩阵 $a'_0(u_i,u_j)-\lambda b'_0(u_i,u_j)$ 的最小特征值，左斜率取最大特征值。乘以面积并求左右导数，对 $\Lambda(g_t)$ 得到同一规则，但使用矩阵
$$
 D(h)_{ij}
   =2\lambda\left[\delta_{ij}\int_M h\,dA_g
                       -\mathcal A\int_M h u_i u_j\,dA_g\right].
 \tag{65.1}
$$
确切地说，任一 $u\in E$ 若 $\|u\|_{L^2}=1$，这个矩阵沿其系数向量的二次型值是
$$
 Q_h(u)=2\lambda\mathcal A\int_M h(\mathcal A^{-1}-u^2)\,dA_g .
 \tag{65.2}
$$
右导数为 $Q_h$ 的最小值，左导数为最大值。若 $\Lambda$ 在保角类中有局部极大，则对每个 $h$，这两个数必须满足
$$
 \min_{\|u\|_2=1,\ u\in E}Q_h(u)\ \le0\le\
     \max_{\|u\|_2=1,\ u\in E}Q_h(u).
 \tag{65.3}
$$
把 (65.3) 称为**保角一阶极大条件**。它不要求双侧导数相等，也不能仅凭它断言一个实际局部极大；曲线在两侧的一阶导数都可以为零。若只考虑固定面积的保角变化，只需把 $g_t$ 再乘 $\mathcal A/\operatorname{Area}_{g_t}(M)$，因 $\Lambda$ 对常数缩放不变，谱量沿曲线的读数相同。

## 65.2 有限个平方怎样组成一个常数

**定理。** 条件 (65.3) 对所有 $h\in C^\infty(M)$ 成立，当且仅当 $E$ 中存在有限个实函数 $f_1,\ldots,f_k$，满足 $\sum_{i=1}^k f_i^2=1$ 处处成立。

**证明。** 写 $\boldsymbol u=(u_1,\ldots,u_m)^{\mathsf T}$。考虑形如 $\boldsymbol u^{\mathsf T}B\boldsymbol u$ 的函数，其中 $B$ 是实对称半正定矩阵且 $\operatorname{tr}B=1$。这些矩阵构成紧凸集（本征值非负且和为 $1$），故函数像 $\mathcal K$ 是有限维函数空间中的紧凸集。矩阵谱分解表明，$\mathcal K$ 正是单位 $u\in E$ 的平方 $u^2$ 的凸包：每个矩阵写成若干单位特征向量的秩一矩阵按本征值加权，反之每个这样的凸组合都取自允许的矩阵。每个 $k\in\mathcal K$ 有 $\int_M k\,dA_g=1$。

令 $c=\mathcal A^{-1}$ 为常函数。若 $c\in\mathcal K$，则对每个 $h$，$\int_M h(c-u^2)\,dA_g$ 的最小与最大值之间包含零，因为它对 $u^2$ 的某个凸组合恰取零。所以 (65.3) 成立。

若 $c\notin\mathcal K$，在 $L^2(dA_g)$ 范数下取 $\mathcal K$ 中到 $c$ 最近的点 $k_0$，令 $h=k_0-c$，它光滑且不为零。对任意 $k\in\mathcal K$，距离平方在从 $k_0$ 到 $k$ 的线段上，于起点的单侧导数非负，因此 $\langle h,k-k_0\rangle_{L^2}\ge0$，从而
$$
 \int_M h(k-c)\,dA_g\ge\|k_0-c\|_{L^2}^2>0 .
$$
对所有单位 $u\in E$ 可取 $k=u^2$，由 (65.2) 可知 $Q_h(u)$ 一致严格为负，和 (65.3) 矛盾。故 (65.3) 等价于 $c\in\mathcal K$。若 $c=\sum_i b_i v_i^2$，$v_i\in E$ 单位、$b_i\ge0$、$\sum_i b_i=1$，令 $f_i=\sqrt{\mathcal A b_i}\,v_i$ 即得到平方和为一。反过来，若已有平方和为一，删掉零函数，再用 $v_i=f_i/\|f_i\|_2$ 与 $b_i=\|f_i\|_2^2/\mathcal A$，便把 $c$ 写成凸组合。

## 65.3 从一阶极大性得到调和映射，而非必然浸入

取定理得到的 $f_i$，令 $F=(f_1,\ldots,f_k):M\to S^{k-1}(1)$。它的坐标满足 $-\Delta_g f_i=\lambda f_i$，由 (64.3) 及乘积法则，$F$ 调和且 $|dF|^2=\lambda$。若还知道 $F$ 弱保角，第六十四章证明了在常数缩放度量后它为极小等距浸入。单独的 (65.3) 没有提供这一额外信息。

例如取无权矩形平坦环面 $(\mathbb R/a\mathbb Z)\times(\mathbb R/b\mathbb Z)$，$a>b>0$。其第一特征空间正是较长方向上的 $\cos(2\pi x/a),\sin(2\pi x/a)$ 的实线性张成，平方和等于一，因此满足保角一阶极大条件。然而任何由这一空间拼出的球面映射只依赖 $x$，秩至多为一，不可能是曲面浸入。圆球则不一样：三个坐标都是第一特征函数，平方和为一，而且所成映射本身是等距的。两者来自同一个变分条件，却保留了不同的切向几何。

## 习题

<div data-mb-exercise="ch65-ex01">

**练习 65.1。** 证明改变第一特征空间的 $L^2$ 正交规范基，只会将 $D(h)$ 正交共轭。若 $h$ 为常数，计算 $D(h)$ 并与整体尺度变换的精确公式比较。

</div>

<div data-mb-exercise="ch65-ex02">

**练习 65.2。** 在第 65.3 节的矩形环面取 $h(x,y)=\cos(4\pi x/a)$。求 $D(h)$ 的两个特征值、$\Lambda(g_t)$ 的左右斜率，并判断它在这个方向上的小变形如何变化。

</div>

<div data-mb-exercise="ch65-ex03">

**练习 65.3。** 证明由第 65.2 节矩阵 $B$ 构造出的球面特征映射中，$B$ 的秩不可能为 $1$。若秩为 $2$，说明为何得到的映射不是曲面浸入，并给出达到这一秩的实例。

</div>

<div data-mb-exercise="ch65-ex04">

**练习 65.4。** 对任一闭曲面度量，用一个归一首特征函数构造光滑的零均值 $h$，使 $t\mapsto\Lambda(e^{2t h}g)$ 在 $t=0$ 的右导数严格为负。由此推出保角类中不存在该谱乘积的局部极小。

</div>

<div data-mb-exercise="ch65-ex05">

**练习 65.5。** 在单位圆球上令 $h=P_2(x_3)=(3x_3^2-1)/2$。利用练习 62.4 的球面矩，求 $D(h)$ 的谱和 $\Lambda(e^{2t h}g_0)$ 在零点的左右导数。

</div>

[查看本章题解](SOLUTIONS.md#第六十五章)
