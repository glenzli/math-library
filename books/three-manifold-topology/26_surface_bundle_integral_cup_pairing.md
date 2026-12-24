# 第二十六章　把杯积沿着一张纤维读出来

一个曲面丛有些一次上同调类沿底圆变化，有些限制到纤维仍然非零。即使第五章的正合列已算出这些类各有几个生成元，也还不知道它们怎样相乘。本章把底圆类的乘法拆成两个可计算的问题：在纤维上取有向交数，以及把纤维上的曲线送进整个三维流形。前者给整数，后者还能发现三重配对看不见的挠元。

## 26.1 上同调中的不变类和余核

设 $F=\Sigma_g$ 是闭连通定向曲面，$f:F\to F$ 是保定向微分同胚，$Y=T_f$ 采用[第五章](05_mapping_tori_and_surface_monodromy.md)的粘合约定 $(x,1)\sim(f(x),0)$。记 $p:Y\to S^1$ 为投影，$i:F\hookrightarrow Y$ 为一张纤维的包含。底圆定向取 $t$ 增大方向；全空间定向取底圆方向在前、纤维定向在后。除非另说，系数均为 $\mathbb Z$。记
$$
L=H^1(F),\qquad A=f^*|_L,\qquad
N=A-I,\qquad K=\ker N,\qquad
\theta=p^*\eta ,
\tag{26.1}
$$
其中 $\eta\in H^1(S^1)$ 在正向基本类上取值 $1$。从柱的底面一点到能与它粘合的顶面一点取一条路径，粘合后便有一条底圆绕数为 $1$ 的闭路。因此 $\theta$ 是本原类，即在 $H^1(Y)$ 中不是另一类的非平凡整数倍。

**命题 26.1（上同调 Wang 短正合列）。** 限制到纤维给出
$$
\begin{aligned}
0&\longrightarrow\mathbb Z\theta\longrightarrow H^1(Y)
\xrightarrow{i^*}K\longrightarrow0,\\
0&\longrightarrow L/NL\longrightarrow H^2(Y)
\xrightarrow{i^*}H^2(F)\longrightarrow0.
\end{aligned}
\tag{26.2}
$$
两个短正合列都作为阿贝尔群分裂；公式本身不指定分裂。

**证明。** 用第五章的两张圆弧积图覆盖 $Y$。在两个重叠部分统一用较大的实参数那张图的纤维坐标；中间重叠处过渡是恒等，跨粘合处从该坐标回到另一图的坐标用 $f$。于是对两张图上的 $j$ 次上同调类 $u,v$，上同调 Mayer–Vietoris 的限制差是
$$
(u,v)\longmapsto (u-v,\ u-f^*v).
$$
源坐标换为 $(u-v,v)$，靶坐标把 $(r,s)$ 换为 $(r,r-s)$，限制差便成为 $(c,v)\mapsto(c,(f^*-I)v)$。故长正合列在 $H^j(Y)$ 两旁截开，左边是 $f^*-I$ 在 $H^{j-1}(F)$ 上的余核，右边是它在 $H^j(F)$ 上的核；右边的映射正是限制到纤维。在 $H^0(F)$ 和 $H^2(F)$ 上 $f^*=I$，分别因为 $F$ 连通和 $f$ 保定向。比较底圆自身两弧覆盖的 Mayer–Vietoris 序列，拉回在每个连通分量的 $H^0$ 上都是同构，所以 $j=1$ 的左边恰是 $\mathbb Z\theta$。最后，$K$ 是自由阿贝尔群的子群，$H^2(F)\cong\mathbb Z$ 也自由；选其基的提升即可分裂两个序列。

称满足 $i^*\tilde a=a$ 的 $\tilde a\in H^1(Y)$ 为 $a\in K$ 的一个**提升**。两个提升只能相差 $\theta$ 的整数倍。下面的乘法恰好不受这个差影响：$\theta^2=p^*(\eta^2)=0$，而 $\eta^2=0$ 是因为底圆没有二次上同调。

## 26.2 两种读取底圆类乘法的方法

在定向曲面上，用
$$
\omega(a,b)=\langle a\smile b,[F]\rangle
\qquad (a,b\in L)
$$
表示它的一次上同调交配对。约定帽积 $\alpha\frown c$ 先取链的前部，使得 $(\alpha\smile\beta)\frown c=\beta\frown(\alpha\frown c)$。在这项约定下，底圆类与全空间基本类的帽积正是有向纤维：
$$
\theta\frown[Y]=i_*[F].
\tag{26.3}
$$
具体地，底圆任一点的相对上同调生成元在短弧上由正向区间的相对生成元代表；拉回后，支撑可限制在纤维的小圆柱邻域。它与局部基本类的帽积把底圆方向消去，留下原来定向的 $F$。由切除与相对到绝对的自然映射，得到 (26.3)。如果同时倒换底圆类和全空间定向，下面的整数等式保持不变。

**定理 26.2（积分交数和积分乘积）。** 任取 $a,b\in K$ 与它们的提升 $\tilde a,\tilde b$，有
$$
\langle\theta\smile\tilde a\smile\tilde b,[Y]\rangle=\omega(a,b).
\tag{26.4}
$$
而且在 $H^2(Y)$ 以 Poincaré 对偶识别为 $H_1(Y)$ 后，$\theta\smile\tilde a$ 对应于 $i_*(a\frown[F])$。在纤维群 $L/NL$ 中，$a$ 的陪集的阶等于这个乘积的阶；特别地
$$
\theta\smile\tilde a=0\quad\Longleftrightarrow\quad a\in NL.
\tag{26.5}
$$
这里零类的阶按群论惯例为 $1$。

**证明。** 先取一次帽积。由 (26.3) 和包含映射的自然性，
$$
(\theta\smile\tilde a)\frown[Y]
=\tilde a\frown i_*[F]=i_*(a\frown[F]).
$$
再用 $\tilde b$ 与它配对，就得到 (26.4)。第五章同调正合列的构造中，来自两张积图的纤维类分别记为 $(a,0)$ 和 $(0,a)$。限制关系 $(a,-a)$ 识别了它们，另一重叠处的关系 $(b,-f_*b)$ 则把绕回差 $b-f_*b$ 约掉。因此 $i_*:H_1(F)\to H_1(Y)$ 的核恰是 $(f_*-I)H_1(F)$。曲面上的 Poincaré 对偶记为 $D_F(a)=a\frown[F]$。由于 $f$ 保定向，$f_*D_F(f^*a)=D_F(a)$，故 $D_F$ 将 $NL$ 映到 $(f_*^{-1}-I)H_1(F)=(f_*-I)H_1(F)$。最后一个等号用到 $f_*^{-1}-I=-(f_*-I)f_*^{-1}$，右边的末因子可逆。于是 $i_*D_F$ 在 $L/NL$ 上诱导单射，保留陪集的阶。全空间的 Poincaré 对偶是同构，这就给出剩余结论。

## 26.3 三重配对全为零，乘积却可能非零

**例题 26.3（积流形）。** 对 $f=I$，$K=L$，(26.2) 在一次上给 $H^1(Y)=\mathbb Z\theta\oplus L$，可取由投影 $Y\to F$ 拉回给出的提升。取常用辛基 $u_j,v_j$，使 $\omega(u_j,v_k)=\delta_{jk}$，且同为 $u$ 或同为 $v$ 的配对为零。于是 $\theta\smile u_j\smile v_j$ 在 $[Y]$ 上取值 $1$。此时 $NL=0$，所以对任何非零 $a\in L$，$\theta\smile a$ 都非零且无穷阶。

**例题 26.4（剪切绕回）。** 令 $F=T^2$，在 $H^1(F)$ 以列坐标取
$$
A=\begin{pmatrix}1&k\\0&1\end{pmatrix},\qquad k\ne0.
$$
这个一次上同调作用可由环面上的转置矩阵线性映射实现。记基为 $u,v$。则 $K=\mathbb Zu$，$NL=k\mathbb Zu$；由 (26.2)，$H^1(Y)\cong\mathbb Z^2$，$H^2(Y)\cong\mathbb Z^2\oplus\mathbb Z/|k|$。任取 $u$ 的提升，(26.5) 说明 $\theta\smile\tilde u$ 的阶为 $|k|$。然而无论怎样再乘一个一次类，它在 $[Y]$ 上的值都为零：这第三类限制到纤维仍在 $\mathbb Zu$ 内，而直线上的交替配对恒为零。只有 $|k|=1$ 时这个二次乘积才真的为零。

反过来，若一个二次类与每个一次类的三维积分都为零，那么它必是挠类：Poincaré 对偶把它变成 $H_1(Y)$ 中被每个 $H^1(Y)=\operatorname{Hom}(H_1(Y),\mathbb Z)$ 消去的元素；一个有限生成阿贝尔群的这些整数值同态恰好消去挠子群。因而“交数都为零”在有理系数下可以判零，在整数系数下只判到挠子群。下一章将用这个区别比较两种同调群相同的曲面丛。

## 习题

[查看本章题解](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1。** 令 $F=S^2$，$f$ 为任意保定向微分同胚。求 $Y$ 四个次数的上同调群。有一个 $i^*\sigma$ 为曲面正向生成元的 $\sigma\in H^2(Y)$；证明 $\theta\smile\sigma$ 是全空间的正向生成元，且不需要选 $f$ 的不动点。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2。** 令 $F=T^2$，$A=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$。求 $H^*(Y)$ 的各次群和正次数类的所有非零乘积，写明用哪两个自由类归一化三次乘积。

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3。** 取例题 26.4 的 $k=4$，$x$ 为 $2u$ 的任意提升。在 $H^2(Y)$ 中求 $\theta\smile x$ 的阶；再求它乘任意一次类后的结果，解释这和已算出的阶为何不冲突。

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4。** 设 $q_m:T_{f^m}\to T_f$ 是第五章的 $m$ 层底圆覆盖，$\theta_m$ 为源空间自己的正底圆类。证明 $q_m^*\theta=m\theta_m$，并用两条不同的计算路线求三次配对 $\langle q_m^*(\theta\smile\tilde a\smile\tilde b),[T_{f^m}]\rangle$。取环面单值变换 $A=-I$、$m=2$，说明源空间相乘非零的纤维一次类为何未必从靶空间拉回。

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5。** 选一条底圆绕数为 $1$ 的闭路 $\gamma$，把每个 $a\in K$ 唯一提升到在 $\gamma$ 上取值 $0$ 的上同调类。证明所有群分裂 $K\to H^1(Y)$ 都能用这种办法得到。可用 $L/K\cong NL$ 自由，以及 $H_1(F)$ 的元素都由闭路表示。

</div>
