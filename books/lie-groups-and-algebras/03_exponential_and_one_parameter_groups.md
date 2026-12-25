# 第三章　矩阵指数与单参数子群

设想平面上有一个质点，它在每一刻的速度，都是把当时的位置向量逆时针转过直角得到的。若它从横轴上的点 $(1,0)$ 出发，起初会向上走；一旦位置变了，速度方向也会跟着变。我们希望找到一张随时间变化的矩阵，用它把任意起点送到相应的当前位置。这样的矩阵还应当经得起一个检验：先按原规则走一段，再从到达的位置按同一规则继续走，结果是不是与把两段时间加起来一次走完相同？这个直觉来自运动规则不随时间改变，但要把它写成矩阵等式，还得知道同一个起点会不会产生两种不同的运动。反过来，若一族矩阵已经具有这样的接续规律，只测出它在起始时刻的变化率，够不够恢复整个运动？

## 3.1 从速度方程到矩阵指数

开头的速度规则把列向量 $(x_1,x_2)^{\mathsf T}$ 变成 $(-x_2,x_1)^{\mathsf T}$。更一般地，设 $n$ 为正整数，固定一个实矩阵 $A\in M_n(\mathbb R)$，考虑位置方程 $x'(t)=Ax(t)$。若要用同一个矩阵 $X(t)$ 处理所有初始位置 $v$，就要求 $x(t)=X(t)v$ 满足这个方程和初值 $x(0)=v$。把 $v$ 依次取为各个标准基向量，得到矩阵方程
$$
X'(t)=AX(t),\qquad X(0)=I_n.
$$
反过来，若这两个矩阵等式成立，把它们作用在任意 $v$ 上，就得到所需的向量方程和初值。

先试写 $X(t)=C_0+tC_1+t^2C_2+\cdots$。初值给出 $C_0=I_n$；在速度方程两边按幂比较系数，则有 $(k+1)C_{k+1}=AC_k$，从而 $C_k=A^k/k!$。这一步只选出了候选级数，还没有说明它能否收敛，或收敛以后能否照这样求导。

**定义 3.1（矩阵指数）。** 对任意正整数 $n$、$A\in M_n(\mathbb R)$ 和 $t\in\mathbb R$，定义
$$
e^{tA}=\sum_{k=0}^{\infty}\frac{t^kA^k}{k!},
$$
其中常数项为 $A^0=I_n$。记 $e^A=e^{1A}$。级数的收敛性由下面的命题保证。

**命题 3.2（收敛与求导）。** 对每个正整数 $n$ 和每个 $A\in M_n(\mathbb R)$，定义 3.1 的级数对所有实 $t$ 绝对收敛，并在每个有界时间区间上一致收敛。所得矩阵函数无穷次可微，且
$$
\left.e^{tA}\right|_{t=0}=I_n,\qquad
\frac{d}{dt}e^{tA}=Ae^{tA}=e^{tA}A.
$$

**证明。** 采用行和范数 $\|B\|=\max_i\sum_j|b_{ij}|$。对同阶方阵 $B,C$，乘法公式给出
$$
\sum_j |(BC)_{ij}|
\le \sum_k |b_{ik}|\sum_j|c_{kj}|
\le \sum_k|b_{ik}|\,\|C\|.
$$
所以 $\|BC\|\le\|B\|\|C\|$，且 $\|I_n\|=1$。在 $|t|\le T$ 上，原级数各项的范数之和由标量级数 $\sum_{k=0}^\infty (T\|A\|)^k/k!$ 控制。对 $k\ge1$，第 $k$ 项的导数为 $t^{k-1}A^k/(k-1)!$；这些导数项的范数之和由 $\|A\|e^{T\|A\|}$ 对应的收敛级数控制。两组估计都与 $t$ 无关，因此原级数和导数级数的尾项都一致趋于零。

逐项求导可由微积分基本定理说明。设部分和为 $S_N(t)$，其导数在 $[-T,T]$ 上一致趋于连续矩阵函数 $G(t)$。由 $S_N(t)=S_N(0)+\int_0^t S_N'(s)\,ds$（逐元素积分），积分误差至多为 $T$ 乘以导数余项的一致范数，故取极限得 $e^{tA}=I_n+\int_0^t G(s)\,ds$。对每个元素再次使用基本定理，并让 $T>0$ 任意，得到
$$
\frac{d}{dt}e^{tA}
=\sum_{k=0}^{\infty}\frac{t^kA^{k+1}}{k!}
=Ae^{tA}=e^{tA}A.
$$
最后两个写法都成立，因为 $A$ 与自己的每个幂可交换，而固定矩阵乘法可以通过极限。取 $t=0$ 得到初值。再由导数等于 $A$ 左乘原函数，反复求导便知该函数无穷次可微。

## 3.2 接续两个时间段

现在我们有了一条满足速度方程的矩阵曲线，但还不知道它是不是唯一的。标量方程常用积分因子来证明唯一性。这里也可以这样做，只不过要先验证矩阵积分因子确实可逆。我们从导数公式建立逆元，再推导加法公式。

**命题 3.3（常系数初值问题）。** 设 $n,m$ 为正整数，$A\in M_n(\mathbb R)$，$X_0\in\mathbb R^{n\times m}$。初值问题
$$
X'(t)=AX(t)\quad(t\in\mathbb R),\qquad X(0)=X_0
$$
在可微函数 $X:\mathbb R\to\mathbb R^{n\times m}$ 中有唯一解 $X(t)=e^{tA}X_0$。此外，对每个 $t\in\mathbb R$，$e^{tA}$ 可逆，且 $(e^{tA})^{-1}=e^{-tA}$。

**证明。** 令 $P(t)=e^{-tA}$，$Q(t)=e^{tA}$。由命题 3.2 和链式法则，$P'=-PA$，$Q'=AQ$，于是
$$
(PQ)'=-PAQ+PAQ=0.
$$
逐个元素用中值定理，得 $P(t)Q(t)=P(0)Q(0)=I_n$。因此 $Q(t)$ 的核为零；它是方阵，所以可逆，且逆矩阵就是 $P(t)$。

由命题 3.2，$Q(t)X_0$ 满足方程和初值。若 $X$ 是任意一个满足条件的解，则
$$
(PX)'=-PAX+PAX=0.
$$
再次逐个元素用中值定理，得 $P(t)X(t)=P(0)X(0)=X_0$。左乘 $Q(t)$，便得 $X(t)=Q(t)X_0$，这就证明了唯一性。

**命题 3.4（同一矩阵的加法公式）。** 对任意正整数 $n$、$A\in M_n(\mathbb R)$ 和 $s,t\in\mathbb R$，有
$$
e^{(s+t)A}=e^{sA}e^{tA}.
$$

**证明。** 固定 $t$，把 $F(s)=e^{(s+t)A}$ 和 $H(s)=e^{sA}e^{tA}$ 都看成关于 $s$ 的函数。由命题 3.2，$F'(s)=AF(s)$，$H'(s)=AH(s)$，而且 $F(0)=H(0)=e^{tA}$。对这个 $n\times n$ 的初值应用命题 3.3，得 $F(s)=H(s)$ 对所有实 $s$ 成立。

把乘积作用在列向量上，右边的矩阵先作用。因此 $e^{sA}e^{tA}$ 表示先走时间 $t$，再走时间 $s$。交换这两段的次序，结果仍然相同，因为 $s+t=t+s$。这里能够交换的是**同一速度规则**下的两次推进。取 $s=-t$，两次推进恰好互相抵消。

## 3.3 单参数子群的初速度

不妨把问题倒过来：先给出一族可以接续的变换，却不告诉我们它遵循什么速度方程。接续律的作用，是把起始时刻的变化率传到任何时刻。

**定义 3.5（单参数子群）。** 设 $G$ 是实可逆矩阵群 $\mathrm{GL}_n(\mathbb R)$ 的子群。若映射 $\gamma:\mathbb R\to G$ 满足
$$
\gamma(0)=I_n,\qquad \gamma(s+t)=\gamma(s)\gamma(t)
\quad(s,t\in\mathbb R),
$$
就称它为 $G$ 中的单参数子群。它是从加法群 $(\mathbb R,+)$ 到 $G$ 的群同态。其像也常称为单参数子群：乘积来自参数之和，逆来自参数的相反数。这里不要求参数化是单射；可微性按矩阵元素来判断。

**命题 3.6（初速度决定可微的单参数子群）。** 设 $n$ 为正整数，$G\le\mathrm{GL}_n(\mathbb R)$，$\gamma:\mathbb R\to G$ 是定义 3.5 中的单参数子群。若 $\gamma$ 在 $0$ 处可微，记 $A=\gamma'(0)$，则 $\gamma$ 在整个 $\mathbb R$ 上无穷次可微，并满足
$$
\gamma'(t)=A\gamma(t)=\gamma(t)A,\qquad
\gamma(0)=I_n,\qquad \gamma(t)=e^{tA}\quad(t\in\mathbb R).
$$
反过来，若 $A\in M_n(\mathbb R)$ 且对每个实 $t$ 都有 $e^{tA}\in G$，则 $t\mapsto e^{tA}$ 是 $G$ 中初速度为 $A$ 的单参数子群。

**证明。** 固定 $t$。由接续律及 $t+h=h+t$，对 $h\ne0$ 有
$$
\frac{\gamma(t+h)-\gamma(t)}{h}
=\frac{\gamma(h)-I_n}{h}\,\gamma(t)
=\gamma(t)\,\frac{\gamma(h)-I_n}{h}.
$$
令 $h\to0$，两种写法分别给出 $A\gamma(t)$ 和 $\gamma(t)A$，所以导数存在且等于两者。现在 $\gamma$ 满足命题 3.3 的初值问题，初值为 $I_n$，故 $\gamma(t)=e^{tA}$；其光滑性由命题 3.2 保证。反过来，若指数曲线取值于 $G$，命题 3.2 给出它的初值和初速度，命题 3.4 给出接续律。

这里可以接回前章“单位元处的切向量”的曲线描述：在矩阵李群 $G$ 中，一条取值于 $G$ 的光滑矩阵曲线若在参数 $0$ 经过 $I_n$，它在 $0$ 处的导数就属于 $T_{I_n}G$。命题 3.6 说明，对于单参数子群，这个切向量不只描述起步，还决定整条曲线。反方向要留意：指数在全体可逆矩阵中有定义，不等于它已经被证明留在指定的 $G$ 中。练习 3.5 会说明，相对闭性怎样保证由群内曲线取得的速度确实生成群内的单参数子群。

**例题 3.7（去掉接续律）。** 在 $\mathrm{GL}_1(\mathbb R)$ 中，曲线 $F(t)=[1+t^2]$ 和常值曲线 $t\mapsto I_1$ 都从单位元出发，且初速度相同，但 $F$ 不是单参数子群。

**解。** 因为 $1+t^2>0$，所以 $F$ 对所有实 $t$ 都取值于可逆矩阵。它满足 $F(0)=I_1$，且 $F'(0)=[0]$，与常值曲线的初速度相同。但 $F(2)=[5]$，而 $F(1)^2=[4]$，连两段各长为 $1$ 的时间都不能按接续律合并。初速度能决定曲线，靠的正是这条接续律。

## 3.4 平面里的匀速旋转

**例题 3.8（二维反对称矩阵的指数）。** 设 $A\in M_2(\mathbb R)$ 且 $A^{\mathsf T}=-A$，记
$$
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
R(\theta)=\begin{pmatrix}\cos\theta&-\sin\theta\\
\sin\theta&\cos\theta\end{pmatrix}.
$$
则有唯一的 $\omega\in\mathbb R$ 使 $A=\omega J$，并且对每个 $t\in\mathbb R$，$e^{tA}=R(\omega t)$。这条曲线是旋转群 $\mathrm{SO}(2)$ 中的单参数子群；当 $\omega\ne0$ 时，它的像是整个旋转群，当 $\omega=0$ 时，它的像只有 $I_2$。

**解。** 反对称条件迫使两个对角元为零，两个非对角元互为相反数，所以 $A=\omega J$，其中 $\omega=A_{21}$。直接相乘得 $J^2=-I_2$，从而 $J^{2k}=(-1)^kI_2$，$J^{2k+1}=(-1)^kJ$。由命题 3.2 的绝对收敛性，可以把定义 3.1 中的偶数次项和奇数次项分别相加。用实变量的余弦和正弦级数，得到
$$
e^{tA}
=\left(\sum_{k=0}^{\infty}\frac{(-1)^k(\omega t)^{2k}}{(2k)!}\right)I_2
+\left(\sum_{k=0}^{\infty}\frac{(-1)^k(\omega t)^{2k+1}}{(2k+1)!}\right)J
=R(\omega t).
$$

这里 $\mathrm{SO}(2)$ 由满足 $Q^{\mathsf T}Q=I_2$ 和 $\det Q=1$ 的实二阶矩阵组成。$R(\theta)$ 的两列是互相正交的单位向量，且其行列式是 $\cos^2\theta+\sin^2\theta=1$，所以它属于 $\mathrm{SO}(2)$。三角函数的加法公式表明，它把极角为 $\phi$ 的非零向量送到长度相同、极角为 $\phi+\theta$ 的向量，并固定原点。命题 3.4 给出 $R(\omega(s+t))=R(\omega s)R(\omega t)$，所以这些旋转按时间接续。

反过来，任何 $Q\in\mathrm{SO}(2)$ 的第一列都是某个单位向量 $(a,b)^{\mathsf T}$。第二列是与它垂直的单位向量，只能是 $(-b,a)^{\mathsf T}$ 或其相反向量；后一个选项会使行列式为 $-1$，所以不能取。选取 $\theta$ 使 $(a,b)=(\cos\theta,\sin\theta)$，就有 $Q=R(\theta)$。若 $\omega\ne0$，取 $t=\theta/\omega$ 即可得到这个 $Q$；若 $\omega=0$，指数始终是 $I_2$。开头的质点对应 $\omega=1$：它的位置方向每单位时间逆时针转过一弧度。

## 3.5 两个不同的矩阵能否分开取指数

同一个 $A$ 的加法公式处理的是两段时间。若换成两个矩阵 $A,B$，就会出现另一个问题：按 $A+B$ 的速度规则走，是否等于分别按 $B$ 和 $A$ 的规则走？起步时两种做法的变化率相同，但这还不足以保证之后也相同。

**命题 3.9（可交换矩阵的加法公式）。** 设 $n$ 为正整数，$A,B\in M_n(\mathbb R)$，且 $AB=BA$。则对每个 $t\in\mathbb R$，
$$
e^{t(A+B)}=e^{tA}e^{tB}.
$$
特别地，$e^{A+B}=e^Ae^B$。

**证明。** 从 $AB=BA$ 逐次推出 $A^kB=BA^k$。因此定义 3.1 中 $e^{tA}$ 的每个部分和都与 $B$ 可交换；取极限，$e^{tA}B=Be^{tA}$。令 $Y(t)=e^{tA}e^{tB}$，由命题 3.2 和乘积法则，
$$
Y'(t)=Ae^{tA}e^{tB}+e^{tA}Be^{tB}=(A+B)Y(t).
$$
又 $Y(0)=I_n$，所以由命题 3.3 对系数矩阵 $A+B$ 的唯一性结论，$Y(t)=e^{t(A+B)}$。

**例题 3.10（不交换时，公式可以失败）。** 取
$$
A=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
B=\begin{pmatrix}0&0\\1&0\end{pmatrix}.
$$
这两个矩阵不交换，且 $e^{A+B}\ne e^Ae^B$。

**解。** $AB$ 的对角元依次是 $1,0$，而 $BA$ 的对角元依次是 $0,1$。因为 $A^2=B^2=0$，定义 3.1 给出
$$
e^Ae^B=(I_2+A)(I_2+B)=\begin{pmatrix}2&1\\1&1\end{pmatrix}.
$$
另一方面，令 $K=A+B$，则 $K^2=I_2$。把 $e^K$ 的绝对收敛级数按奇偶次分开，得到
$$
e^{A+B}
=\left(\sum_{k=0}^{\infty}\frac{1}{(2k)!}\right)I_2
+\left(\sum_{k=0}^{\infty}\frac{1}{(2k+1)!}\right)K.
$$
由于 $K$ 的对角元都是零，$e^{A+B}$ 的两个对角元相等，而 $e^Ae^B$ 的两个对角元不等。这不影响命题 3.4：把 $A+B$ 当作一个固定矩阵，它的指数仍然满足时间的接续律。

## 3.6 从趋近单位元的矩阵提取速度

[第二章](02_matrix_lie_groups_and_tangent.md)为平面旋转群直接写出了圆坐标。如果只知道一个矩阵子群在可逆矩阵空间中闭，手上可能既没有定义它的方程，也没有坐标。能观察到的是一串趋近单位元的群元素：如果这些元素各走很短的一步，就可以把同一步走上许多次。矩阵指数的局部逆让我们能在取极限前量出每一步的速度。

以下取 $\mathbb K=\mathbb R$ 或 $\mathbb C$，$n\ge 1$，矩阵空间 $E=M_n(\mathbb K)$ 一律看成实向量空间。记 $I=I_n$，用本章的级数定义 $\exp:E\to\mathrm{GL}_n(\mathbb K)$。前面的行和范数估计及指数的求导、加法公式在复矩阵上也成立：矩阵元素改用复数绝对值，时间 $t$ 仍取实数，证明逐项适用。特别地，$\exp X$ 的逆是 $\exp(-X)$。目标空间 $\mathrm{GL}_n(\mathbb K)$ 由连续行列式的非零条件给出，是 $E$ 的开集。

**命题 3.11（单位元附近的矩阵对数）。** 在 $E$ 中存在 $0$ 的开邻域 $U$，使 $\exp|_U$ 是到 $I$ 的某个开邻域 $W\subseteq\mathrm{GL}_n(\mathbb K)$ 的微分同胚。其逆 $\log:W\to U$ 满足 $\log I=0$，且 $D\log_I=\operatorname{id}_E$。两个微分里的切空间都以环境坐标识别为 $E$。

**证明。** 对 $\|X\|\le R$，$X^k/k!$ 的 $r$ 阶实导数是把 $r$ 个方向矩阵插入不同因子位置所得的和。方向矩阵范数至多为 $1$ 时，每项范数至多为 $R^{k-r}/k!$，而项数为 $k!/(k-r)!$。因此 $k\ge r$ 时，导数的算子范数由 $R^{k-r}/(k-r)!$ 控制，$k<r$ 时该导数为零。每阶导数级数在有界球上一致收敛。对各坐标方向上的线段使用微积分基本定理，逐阶得到和函数的相应导数，所以 $\exp$ 光滑。常数项为 $I$，一次项为 $X$，故 $D\exp_0=\operatorname{id}_E$。

这里调用《数学分析》第十二章定理 12.2 的有限维逆函数定理。实欧氏开集间的 $C^1$ 映射在某点的微分可逆时，在该点附近有 $C^1$ 局部逆。逆的微分是在对应原像处对原微分取逆。若原映射光滑，矩阵求逆的光滑性与这个公式逐阶给出光滑的局部逆。此处输入和输出的维数都是 $\dim_{\mathbb R} E$，且在 $0$ 处的微分可逆，因此得到所述局部逆和它在 $I$ 处的微分。

**引理 3.12（短步的整数幂极限）。** 设 $H\le\mathrm{GL}_n(\mathbb K)$ 在 $\mathrm{GL}_n(\mathbb K)$ 中相对闭。若 $Z_j\in E$ 满足 $\exp Z_j\in H$，且存在正实数 $\lambda_j\to+\infty$ 使 $\lambda_j Z_j\to X\in E$，则对每个 $t\in\mathbb R$ 有 $\exp(tX)\in H$。

**证明。** 固定 $t$，令 $m_j=\lfloor t\lambda_j\rfloor\in\mathbb Z$。因为 $|m_j/\lambda_j-t|\le 1/\lambda_j$，所以
$$
m_j Z_j=\frac{m_j}{\lambda_j}\,(\lambda_j Z_j)\longrightarrow tX.
$$
对同一个矩阵使用命题 3.4 的加法公式，再使用逆元公式，得 $(\exp Z_j)^{m_j}=\exp(m_j Z_j)$，包括 $m_j$ 为负数或零的情形。每个整数幂都在 $H$ 中，而连续性给出极限 $\exp(tX)$。这个极限仍可逆，正是相对闭性可以使用的地方。

## 3.7 闭性怎样产生子群坐标

对相对闭子群 $H$，先从指数定义一个候选空间
$$
\mathfrak h=\{X\in E:\exp(tX)\in H\text{ 对所有 }t\in\mathbb R\}.
$$
如果 $\mathfrak h$ 是线性空间，就可以在环境矩阵空间选一个线性补空间，沿这两个方向分别取指数。引理 3.12 将用来排除补空间方向中任意接近单位元的子群元素。

**定理 3.13（矩阵闭子群定理）。** 设 $\mathbb K=\mathbb R$ 或 $\mathbb C$，$n\ge1$，$H\le\mathrm{GL}_n(\mathbb K)$。则 $H$ 是取相对拓扑的实嵌入李子群，当且仅当 $H$ 在 $\mathrm{GL}_n(\mathbb K)$ 中闭。此时单位元切空间 $T_IH$ 在 $E$ 中恰为上式的 $\mathfrak h$，它在矩阵交换子 $[X,Y]=XY-YX$ 下闭合。

**证明。** 先设 $H$ 相对闭。零矩阵属于 $\mathfrak h$。若 $X\in\mathfrak h$ 且 $c\in\mathbb R$，$\exp(t(cX))=\exp((tc)X)\in H$，故 $cX\in\mathfrak h$。要检验加法，取 $X,Y\in\mathfrak h$，对充分小的实 $s$ 定义
$$
Z(s)=\log\bigl(\exp(sX)\exp(sY)\bigr).
$$
乘积在 $s=0$ 处为 $I$，连续性保证它在足够短的区间内落在命题 3.11 的 $W$。按乘积法则和 $D\log_I=\operatorname{id}_E$，有 $Z(0)=0$、$Z'(0)=X+Y$。因此 $jZ(1/j)\to X+Y$，且对充分大的正整数 $j$，$\exp Z(1/j)$ 是 $H$ 中两个元素的乘积。以 $\lambda_j=j$ 用引理 3.12，得到 $X+Y\in\mathfrak h$。

对 $g\in H$ 和 $Y\in\mathfrak h$，逐项共轭指数级数给出
$$
\exp(t\,gYg^{-1})=g\exp(tY)g^{-1}\in H.
$$
所以 $gYg^{-1}\in\mathfrak h$。给定 $X,Y\in\mathfrak h$，取 $g=\exp(sX)$。曲线 $s\mapsto\exp(sX)Y\exp(-sX)$ 留在 $\mathfrak h$ 中，在 $0$ 处的导数由乘积法则算得 $XY-YX$。差商属于 $\mathfrak h$，而有限维环境中的线性子空间闭，故 $[X,Y]\in\mathfrak h$。

选实线性补空间 $V$ 使 $E=\mathfrak h\oplus V$。在 $V$ 中存在 $0$ 的开邻域 $B$，满足
$$
Y\in B,\quad\exp Y\in H \quad\Longrightarrow\quad Y=0.
$$
若不存在，便可选 $0\ne Y_j\in V$，使 $\|Y_j\|<1/j$ 且 $\exp Y_j\in H$。有限维空间 $V$ 的单位球面紧，故取子列后有 $Y_j/\|Y_j\|\to Y_\infty\in V$，其中 $\|Y_\infty\|=1$。以 $\lambda_j=1/\|Y_j\|$ 用引理 3.12，推出 $Y_\infty\in\mathfrak h$，与 $V\cap\mathfrak h=\{0\}$ 矛盾。若 $V=\{0\}$，取 $B=\{0\}$ 即可。

现在考虑实光滑映射
$$
\Phi:\mathfrak h\times V\longrightarrow \mathrm{GL}_n(\mathbb K),
\qquad (X,Y)\longmapsto\exp X\,\exp Y.
$$
它在 $(0,0)$ 处的微分是 $(A,C)\mapsto A+C$，因直和分解而可逆。再用有限维逆函数定理，取 $\mathfrak h$ 与 $V$ 中的开邻域 $U_{\mathfrak h}$ 和 $U_V$，使 $\Phi$ 把 $U_{\mathfrak h}\times U_V$ 微分同胚地送到 $I$ 的一个开邻域 $\Omega$。这里可取 $U_V\subseteq B$：在局部可逆的定义域内缩成开积集，其像仍开。由于 $\exp X\in H$，
$$
\Phi(X,Y)\in H
\quad\Longleftrightarrow\quad \exp Y\in H
\quad\Longleftrightarrow\quad Y=0
\qquad(X\in U_{\mathfrak h},\ Y\in U_V).
$$
在环境坐标 $\Phi^{-1}$ 中，$H\cap\Omega$ 就是坐标切片 $U_{\mathfrak h}\times\{0\}$。对任意 $g\in H$，环境左平移把 $\Omega$ 光滑地送到 $g\Omega$，把 $H\cap\Omega$ 送到 $H\cap g\Omega$。这些切片坐标覆盖整个 $H$，给出相对拓扑下的嵌入子流形。过渡映射由光滑环境换图限制到切片，再投影到自由坐标，因而光滑。乘法与求逆的值仍在 $H$，在输出的切片坐标中取自由分量即可验证其光滑性。$\Phi$ 在 $(0,0)$ 处将切片的速度 $(A,0)$ 送到 $A$，故 $T_IH=\mathfrak h$。

反过来，设 $H$ 是取相对拓扑的嵌入李子群。在单位元取一张环境坐标，把 $H\cap W_0$ 写成开坐标域中的切片，于是它在环境开邻域 $W_0$ 中闭。记 $\overline H$ 为 $H$ 在 $\mathrm{GL}_n(\mathbb K)$ 中的闭包。连续的乘法与求逆保证 $\overline H$ 仍是子群。因为 $W_0$ 开且 $H\cap W_0$ 在其中闭，有 $W_0\cap\overline H=W_0\cap H$。任取 $a\in\overline H$，开邻域 $aW_0^{-1}$ 与 $H$ 相交。若 $h$ 在交集中，则 $h^{-1}a\in W_0\cap\overline H\subseteq H$，故 $a\in H$。这就证明了相对闭性。

**例题 3.14（行列式等于一的子群）。** 对 $n\ge1$，求实矩阵群 $\mathrm{SL}_n(\mathbb R)=\{A\in\mathrm{GL}_n(\mathbb R):\det A=1\}$ 的单位元切空间，并在单位元附近写出定理 3.13 的补空间坐标。

**解。** 行列式的乘法性和连续性给出子群性质和相对闭性。给定 $X\in M_n(\mathbb R)$，令 $d(t)=\det(\exp(tX))$。由列的多重线性，$\det(I+tX)$ 的一次项是 $t\operatorname{tr}X$：依次将单位矩阵的一列换成 $X$ 的对应列，只留下该列的对角项。链式法则给出 $d'(0)=\operatorname{tr}X$。命题 3.4 给出 $d(t+s)=d(t)d(s)$，从而 $d'(t)=d(t)\operatorname{tr}X$、$d(0)=1$。对 $d(t)e^{-t\operatorname{tr}X}$ 求导可知它恒等于 $1$。于是
$$
T_I\mathrm{SL}_n(\mathbb R)
=\{X\in M_n(\mathbb R):\operatorname{tr}X=0\},
\qquad \dim_{\mathbb R}\mathrm{SL}_n(\mathbb R)=n^2-1.
$$
迹的核在这里是余维一，因为 $\operatorname{tr}I=n$。取补空间 $\mathbb RI$，则 $(X,sI)\mapsto e^Xe^{sI}=e^s e^X$。对足够接近 $I$ 的实可逆矩阵 $A$，由行列式得到 $s=\tfrac1n\log(\det A)$，这里 $\det A>0$，$\log$ 是实对数。第一坐标是命题 3.11 的矩阵对数 $X=\log(e^{-s}A)$。群内元素恰好取 $s=0$。当 $n=1$ 时，群为单点，第一坐标空间为 $\{0\}$。

**反例 3.15（失去闭性的短步）。** 令 $R(\theta)$ 为例题 3.8 的旋转矩阵，考虑 $D=\{R(2\pi q):q\in\mathbb Q\}\le\mathrm{SO}(2)$。旋转角相加保证它是子群。有理数稠密使 $D$ 在 $\mathrm{SO}(2)$ 中稠密，它却不含角度为 $2\pi\sqrt{2}$ 的旋转。若 $\exp(tX)\in D$ 对所有实 $t$ 成立，则这条光滑曲线在 $0$ 处的速度属于 $T_I\mathrm{SO}(2)=\mathbb RJ$，其中 $J=R'(0)$。写 $X=bJ$。若 $b\ne0$，例题 3.8 表明曲线遍历整个 $\mathrm{SO}(2)$，因而只能有 $X=0$。但序列 $R(2\pi/j)$ 对 $j\ge2$ 是非单位的群元素，且趋于 $I$。按定理 3.13 的证明，闭子群若只有零指数方向，单位元在相对拓扑中就会孤立。这个序列给出了闭性在该步的作用。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1。** 给定 $a,b,u,v\in\mathbb R$，令 $A=\begin{pmatrix}a&b\\0&a\end{pmatrix}$。求对所有实 $t$ 成立的 $e^{tA}$ 公式，并解初值问题 $x'=Ax$，$x(0)=(u,v)^{\mathsf T}$。公式也应适用于 $a=0$ 或 $b=0$。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2。** 设 $G$ 为所有形如
$$
P(x,y,z)=\begin{pmatrix}1&x&z\\0&1&y\\0&0&1\end{pmatrix},
\qquad x,y,z\in\mathbb R
$$
的矩阵组成的群。求出 $G$ 中所有在 $0$ 处可微的单参数子群 $t\mapsto P(x(t),y(t),z(t))$，用 $a=x'(0)$、$b=y'(0)$、$c=z'(0)$ 表示。什么条件下 $z(t)$ 是 $t$ 的线性函数？

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3。** 设 $Q:\mathbb R\to\mathrm{SO}(2)$ 是在 $0$ 处可微的单参数子群。证明存在唯一的 $\omega\in\mathbb R$ 使 $Q(t)=R(\omega t)$ 对所有实 $t$ 成立。求出所有使 $Q(t)=I_2$ 的参数，并确定何时有最小正周期。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4。** 设 $n$ 为正整数，$A,B\in M_n(\mathbb R)$，矩阵李括号为 $[A,B]=AB-BA$。证明
$$
\lim_{t\to0}\frac{e^{tA}e^{tB}-e^{t(A+B)}}{t^2}=\frac12[A,B].
$$
由此给出存在 $\delta>0$、使等式 $e^{t(A+B)}=e^{tA}e^{tB}$ 对所有 $|t|<\delta$ 都成立的充要条件。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5。** 设 $n$ 为正整数，$G\le\mathrm{GL}_n(\mathbb R)$ 在 $\mathrm{GL}_n(\mathbb R)$ 中相对闭，即 $G$ 中的序列若收敛到可逆矩阵，其极限仍属于 $G$。给定 $\varepsilon>0$ 和曲线 $\alpha:(-\varepsilon,\varepsilon)\to G$，设它在 $0$ 处可微，且 $\alpha(0)=I_n$、$\alpha'(0)=A$。证明对每个实 $t$，
$$
\lim_{k\to\infty}\alpha(t/k)^k=e^{tA},
$$
其中只取使 $t/k$ 落在曲线定义域内的正整数 $k$。推出 $t\mapsto e^{tA}$ 是 $G$ 中初速度为 $A$ 的唯一在 $0$ 处可微的单参数子群。提示：比较 $\alpha(t/k)$ 与 $e^{(t/k)A}$，在 $k$ 个因子的乘积中逐个替换。

</div>

<div data-mb-exercise="ch03-ex06">

**练习 3.6（保持一个对称双线性型）。** 给定可逆实对称矩阵 $B\in M_n(\mathbb R)$，$n\ge1$。证明 $O(B)=\{A\in\mathrm{GL}_n(\mathbb R):A^{\mathsf T}BA=B\}$ 是相对闭子群，其单位元切空间由 $X^{\mathsf T}B+BX=0$ 刻画。求它的维数。允许 $B$ 对应不定的双线性型。

</div>

<div data-mb-exercise="ch03-ex07">

**练习 3.7（两组约束的交）。** 若 $H_1,H_2$ 都是 $\mathrm{GL}_n(\mathbb R)$ 的相对闭子群，证明 $H_1\cap H_2$ 是嵌入李群且 $T_I(H_1\cap H_2)=T_IH_1\cap T_IH_2$。取 $n=3$、$H_1=O(I_3)$、$H_2=O(\operatorname{diag}(1,1,2))$，描述交群的全部矩阵，并求其切空间。

</div>

<div data-mb-exercise="ch03-ex08">

**练习 3.8（复矩阵中的实方向）。** 对 $n\ge1$，记 $A^*=\overline A^{\mathsf T}$，令 $\mathrm U(n)=\{A\in\mathrm{GL}_n(\mathbb C):A^*A=I_n\}$。证明它是相对闭子群，单位元切空间为 $\{X:X^*+X=0\}$。求该空间的实维数，并判断当 $0\ne X\in T_I\mathrm U(n)$ 时 $\mathrm iX$ 是否仍在同一空间中。

</div>
