# 第十四章　奇素数阶循环群：一次类之外还需要一个二次类

二阶群的类空间里，一个一次类的所有乘方都没有消失。如果把反足识别换成每次转过五分之一圈，仍然能在每个次数找到一个非零的模五类；但这次，一次类的平方反而已经为零。只看各次维数就会把两个不同的环误认成同一个。本章把无穷维透镜空间视为复射影空间上的圆束，利用纤维绕行的次数来算 Euler 类，再从 Gysin 正合列分辨哪些类来自底、哪些还沿着纤维方向。最后用改变系数所产生的 Bockstein 把一次和二次生成元配对，这样它们在群自同构下怎样改变也可以直接算出。

## 14.1 把转圈取商变成张量幂

固定奇素数 $p$，令 $C_p=\langle s\rangle$，写 $\zeta=e^{2\pi i/p}$。让 $s$ 在单位球 $S^{2N+1}\subset\mathbb C^{N+1}$ 上同时把全部坐标乘 $\zeta$。这个作用自由：有一个坐标非零，固定该坐标的幂只能是单位元。让 $N$ 增大并取 CW 弱拓扑，得到 $S^\infty$ 上的自由作用；它是前面见过的可缩球（第 5 章练习 5.5 与第 7.1 节）。其商写作
$$
E=S^\infty/C_p .
$$
可用圆的正 $p$ 边形剖分将各有限球写成圆的连接：坐标形式 $z_j=\sqrt{t_j}\,e^{i\theta_j}$，$t_j\ge0,\sum t_j=1$。旋转同时作用于各圆，且每个非单位元不固定任何单形为集合，因此商仍按单形轨道拼成 CW 复形。有限群自由作用给普遍覆盖 $S^\infty\to E$，故 $E$ 与第 5 章的 $BC_p$ 都是 $K(C_p,1)$，给出同一类空间的另一模型。以后直接用它计算 $BC_p$ 的上同调。

设 $\mathcal T$ 是 $\mathbb CP^\infty$ 上的复重言线丛，纤维是该点所表示的复直线，记 $a=c_1(\overline{\mathcal T})$。按第 7.1 节，$a$ 是 $H^2(\mathbb CP^\infty;\mathbb Z)$ 的一个生成元，底空间的整系数上同调环为 $\mathbb Z[a]$。单位向量 $z$ 先给出其张成的直线；把同一直线上的单位向量按 $\zeta$ 的幂识别后，还有一个方便的纤维坐标：
$$
[z]\longmapsto z^{\otimes p}\in S(\mathcal T^{\otimes p}).
\tag{14.1}
$$
它对 $\zeta$ 不变，并且在各条直线的单位向量上，两个张量幂相等当且仅当原向量相差一个 $p$ 次单位根。逐纤维取单位基向量作局部平凡化，(14.1) 就是圆商上由 $z\mapsto z^p$ 诱导的圆同胚，故它给出圆束同构 $E\cong S(\mathcal T^{\otimes p})$。写其投影为 $q:E\to\mathbb CP^\infty$。复线丛的 Euler 类等于第一 Chern 类，张量幂把第一 Chern 类乘 $p$（例如将转移函数取 $p$ 次方后，圆值函数的绕数就乘 $p$），故这个圆束的 Euler 类为 $-pa$。这个负号由选取共轭线丛的 $a$ 决定，下面的理想不受它影响。

## 14.2 两种系数给两幅不同的环

对系数环 $R$，圆束的 Gysin 正合段写作
$$
H^{j-2}(B;R)\xrightarrow{\ \smile e\ } H^j(B;R)
\xrightarrow{q^*}H^j(E;R)
\xrightarrow{q_!}H^{j-1}(B;R)
\xrightarrow{\ \smile e\ }H^{j+1}(B;R),
\tag{14.2}
$$
其中 $B=\mathbb CP^\infty$。这个顺序来自圆盘束与球面束的长正合列：将相对群用定向实二平面丛的 Thom 同构换到底空间，拉回零截面的相对 Thom 类就是 $e$。边界映射换到底空间后记作 $q_!$（纤维积分）。因为 Thom 同构和正合列中的映射与偶次底空间类的杯积相容，$q_!((q^*c)\smile d)=c\smile q_!(d)$，其中 $c$ 从底空间取为偶次类。下面只用此形式，不涉及奇次底类的符号约定。

**定理 14.1（整数环与模 $p$ 环）。** 令 $u_{\mathbb Z}=q^*a$，记其模 $p$ 约化为 $u$，则
$$
H^*(BC_p;\mathbb Z)\cong\mathbb Z[u_{\mathbb Z}]/(p u_{\mathbb Z}),\quad |u_{\mathbb Z}|=2 .
\tag{14.3}
$$
存在唯一的一次类 $v$ 满足 $\beta(v)=u$，其中 $\beta$ 是由 $0\to\mathbb F_p\xrightarrow{\cdot p}\mathbb Z/p^2\to\mathbb F_p\to0$ 给出的 Bockstein。对这组生成元，
$$
H^*(BC_p;\mathbb F_p)\cong\mathbb F_p[u]\otimes\Lambda(v),
\qquad |u|=2,\quad |v|=1,\quad v^2=0 .
\tag{14.4}
$$

**证明。** 在整数系数下，乘 $-pa$ 在 $\mathbb Z[a]$ 中单射，故 (14.2) 使 $q^*$ 满射，核为 Euler 类生成的理想。它是环同态，直接得 (14.3)。特别地，$H^1(E;\mathbb Z)=0$，$H^2(E;\mathbb Z)\cong\mathbb Z/p$。

改为 $\mathbb F_p$，Euler 类为零，于是 (14.2) 给短正合列
$$
0\longrightarrow H^j(B;\mathbb F_p)\xrightarrow{q^*} H^j(E;\mathbb F_p)
 \xrightarrow{q_!}H^{j-1}(B;\mathbb F_p)\longrightarrow0 .
$$
偶次群的生成元是 $u^i$。先取一次非零类 $v_0$，规范到 $q_!(v_0)=1$。于是 $q_!(u^i v_0)=a^i\bmod p$，说明 $u^i v_0$ 生成相应奇次群。由杯积的分次交换性有 $v_0^2=-v_0^2$，而 $p$ 是奇素数，$2$ 可逆，故平方为零。换任意非零的一次生成元都保持这些环关系。

还需说明 Bockstein 的规范化。在系数列 $0\to\mathbb Z\xrightarrow{\cdot p}\mathbb Z\to\mathbb F_p\to0$ 的长正合列中，连接映射 $H^1(E;\mathbb F_p)\to H^2(E;\mathbb Z)$ 是同构，因为左边的整系数一次群为零，右边乘 $p$ 后为零。再把系数列第一项模 $p$、中项模 $p^2$，得到到定义 $\beta$ 的短正合列的自然映射；故 $\beta$ 等于这个连接映射后接整系数约化。约化在 $H^2(E;\mathbb Z)$ 上送 $u_{\mathbb Z}$ 到非零的 $u$，于是 $\beta$ 是一次到二次之间的同构。存在唯一 $v$ 使 $\beta(v)=u$，改用这个非零生成元，得到 (14.4)。$\square$

## 14.3 Bockstein 怎样读出自然变换

对 $\mathbb F_p$ 值上同调类，Bockstein 用模 $p^2$ 的上链提升来计算：提升 $b$ 后，若 $d\widetilde b$ 被 $p$ 整除，便将商除出再模 $p$。改变提升只改差一个上边界；同样的方法对杯积的上链求导，用 $d(\widetilde b\smile\widetilde c)=d\widetilde b\smile\widetilde c+(-1)^{|b|}\widetilde b\smile d\widetilde c$，得到
$$
\beta(bc)=\beta(b)c+(-1)^{|b|}b\beta(c).
\tag{14.5}
$$
因为 $u$ 可由整数系数的 $u_{\mathbb Z}$ 约化，$\beta(u)=0$。对本章规范化的 $v$，因此 $\beta(u^i)=0$、$\beta(u^i v)=u^{i+1}$。同一次数可由群维数确定生成元是否存在，但有了这个运算，才能具体说明一次生成元和选定的二次生成元是怎样对齐的。

**例 14.2（换群生成元）。** 若 $\varphi_j:C_p\to C_p$ 把 $s$ 送到 $s^j$，则 $B\varphi_j$ 在 $v,u$ 上的拉回分别为 $jv,ju$，标量在 $\mathbb F_p$ 中读。因为一次上同调识别为 $\operatorname{Hom}(C_p,\mathbb F_p)$，拉回就是预合成 $\varphi_j$，故 $v$ 乘 $j$。二次的结果靠 $\beta(v)=u$ 及连接映射自然性，不必另猜一个标量。

对照阅读：Allen Hatcher，[Algebraic Topology：Cohomology，例 3.41](https://pi.math.cornell.edu/~Hatcher/AT/ATch3.pdf#page=67)，以及 [Gysin 序列](https://pi.math.cornell.edu/~Hatcher/AT/ATch4.4.pdf#page=18)。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 在重言线丛 $\mathcal T$ 的两套单位局部坐标中，若转移函数为 $g$，写出取 $p$ 次单位根商后对应的新转移函数，并解释为什么对 Euler 类要乘 $p$ 而不是 $1/p$。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 取 $p=7$。逐个判断 $v^2,u^4,u^3v$ 是否为零，给出非零类的次数，并计算 $\beta(3u^2v+2u^3)$（允许对非齐次和逐次作用）。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 把 (14.2) 的系数换成 $\mathbb Q$，求 $H^*(BC_p;\mathbb Q)$。既然所有正次有理上同调都为零，为什么不能把 $BC_p$ 视作可缩空间？

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 将无限维球换为 $S^5\subset\mathbb C^3$，仍用等权旋转。利用 $S^5/C_p\to\mathbb CP^2$ 的 Gysin 正合列，求各次整系数上同调群，并指出最高次的类来源为何不同。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 取 $j$ 不被 $p$ 整除。算 $B\varphi_j$ 在 $u^r$ 与 $u^rv$ 上的拉回系数。若 $j=-1$，哪些正偶次生成元被保持，哪些被取负？

</div>
