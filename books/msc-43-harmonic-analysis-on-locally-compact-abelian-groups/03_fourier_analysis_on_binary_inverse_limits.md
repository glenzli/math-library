# 第三章　用越来越细的有限商读出傅里叶系数

把整数按奇偶分两类，所得两点空间只有两种频率。继续按除以四、八、十六的余数细分，每次增加若干频率，同时保留此前的频率和测量结果。我们把所有层次的余数放进同一个紧群，先求每个频率在哪一层出现，再证明每个平方可积函数都能由这些有限层的精确展开恢复。

## 3.1 平移平均和傅里叶变换

设 $G$ 带有 Haar 测度 $\mu$。对复值 $f,g\in L^1(G,\mu)$，定义卷积和傅里叶变换为

$$
(f*g)(x)=\int_G f(y)g(x-y)\,d\mu(y),\qquad
\widehat f(\chi)=\int_G f(x)\overline{\chi(x)}\,d\mu(x).
$$

前一个积分在几乎处处的 $x$ 绝对收敛，因为 Tonelli 定理和平移不变性给出

$$
\int_G\int_G |f(y)g(x-y)|\,d\mu(y)\,d\mu(x)
=\|f\|_1\|g\|_1.
$$

由此同时得到 $\|f*g\|_1\leq\|f\|_1\|g\|_1$，且更换任一输入的代表元不改变所得 $L^1$ 元素。变换满足 $|\widehat f|\leq\|f\|_1$，它在对偶群上连续。给定误差，先在一列递增、并为 $G$ 的紧集上截取一个足够大的紧集 $K$，使 $\int_{G\setminus K}|f|$ 足够小。对 $\chi,\psi\in\widehat G$，有

$$
|\widehat f(\chi)-\widehat f(\psi)|
\leq \|f\|_1\sup_K|\chi-\psi|+2\int_{G\setminus K}|f|.
$$

第一章的可数紧覆盖保证可以作这样的截取。

<a id="lca-convolution-transform"></a>

**命题 3.1（卷积变乘积）。** 对 $f,g\in L^1(G,\mu)$ 和 $\chi\in\widehat G$，有 $\widehat{f*g}(\chi)=\widehat f(\chi)\widehat g(\chi)$。

**证明。** 上面的绝对可积性允许使用 Fubini 定理。对每个 $y$ 换 $z=x-y$，使用 $\overline{\chi(z+y)}=\overline{\chi(z)}\,\overline{\chi(y)}$，所得积分为

$$
\int_G f(y)\overline{\chi(y)}
\left(\int_G g(z)\overline{\chi(z)}\,d\mu(z)\right)d\mu(y).
$$

这就是所需乘积。$\square$

## 3.2 相容余数构成的紧群

令

$$
D=\{(x_1,x_2,\ldots):x_n\in\mathbb Z/2^n\mathbb Z,\quad
 x_{n+1}\equiv x_n\pmod{2^n}\}.
$$

在每一坐标按对应模数相加。记 $\pi_n(x)=x_n$，$U_n=\ker\pi_n$，并约定 $U_0=D$。若 $x\ne y$，定义 $d(x,y)=2^{-r}$，其中 $r$ 是它们从第一个坐标开始连续相同的坐标数，另取 $d(x,x)=0$。两对点若均在前 $r$ 个坐标相同，则第三对也在这些坐标相同，这给出超度量三角不等式。$x+U_n$ 恰是 $d(x,y)\leq 2^{-n}$ 的一组开闭邻域。加法和取负在这个拓扑中连续，因为在前 $n$ 层的运算只需要前 $n$ 层的坐标。

从任意序列先选第一个坐标固定的子列，再逐层选定下一坐标，取对角子列便得到一个坐标逐层相同的极限序列。每个有限层的相容关系在极限中仍成立，故极限在 $D$。从而 $D$ 是紧度量阿贝尔群。任取一个余数的整数代表 $k$，其各层的余数给出 $D$ 中的点，因此每个 $\pi_n$ 满射。由第一章定理 1.2，$D$ 有唯一 Haar 概率测度 $m$；它对每个 $U_n$ 陪集给同样的质量，因而该质量为 $2^{-n}$。

<a id="binary-inverse-limit-dual"></a>

**命题 3.2（特征标在有限层出现）。** 对每个 $\chi\in\widehat D$，存在 $n\geq1$ 和 $0\leq j<2^n$ 使

$$
\chi(x)=e(jx_n/2^n).
$$

同一频率的不同层写法通过 $(j,n)\mapsto(2j,n+1)$ 相容。特别地，$\widehat D$ 同构于离散群 $\mathbb Z[1/2]/\mathbb Z$。

**证明。** $\mathbb S^1$ 的任何完全落在开右半圆的子群都平凡。若子群中有非单位元 $e^{i\theta}$，可取 $0<|\theta|\leq\pi$。如果 $|\theta|\geq\pi/2$，它本身已经不在开右半圆内。否则取最小的正整数 $k$ 使 $k|\theta|\geq\pi/2$，则 $\pi/2\leq k|\theta|<\pi$，其 $k$ 次幂也离开开右半圆。

由 $\chi$ 在零点连续，存在 $U_n$ 使 $\chi(U_n)$ 落入上述开半圆。$U_n$ 是子群，故 $\chi(U_n)=\{1\}$。第二章定理 2.3 给出 $\chi$ 来自有限商 $D/U_n\simeq\mathbb Z/2^n\mathbb Z$，再用有限循环群的特征标公式得到所示写法。到下一层时，$x_{n+1}$ 与 $x_n$ 同余，频率 $2j/2^{n+1}$ 给出同一个相位。在共同的更细层比较，可知两种写法等价恰当且仅当两个有理频率相差整数。

由于 $D$ 紧，紧开拓扑就是在 $D$ 上一致收敛。非平凡特征标的像子群不能完全落入开右半圆，故它与恒一函数的一致距离至少为 $\sqrt{2}$。取任意两个不同特征标的比值也有相同结论，因此对偶群离散。$\square$

<a id="binary-inverse-limit-plancherel"></a>

## 3.3 有限层展开的极限

记 $V_n$ 为在每个 $U_n$ 陪集上常值的复值函数所成的子空间，令

$$
P_nf(x)=2^n\int_{U_n} f(x+y)\,dm(y).
$$

它把函数换成每个陪集上的平均。对 $f\in L^2(D,m)$，每个有限陪集上的积分都存在，且代表元的更换不影响这些有限个值。在每个陪集上，$f-P_nf$ 的积分为零，故 $f-P_nf$ 与所有 $V_n$ 中函数的 $L^2$ 内积为零。因此 $P_n$ 是到 $V_n$ 的正交投影，且 $\|P_n\|_{2\to2}\leq1$。

若 $f$ 连续，陪集直径至多 $2^{-n}$，由一致连续性知 $P_nf\to f$ 一致。紧度量空间中连续函数在有限 $L^2$ 测度空间中稠密（《测度与积分》推论 13.3）。对一般 $f\in L^2$，用连续 $h$ 得

$$
\|P_nf-f\|_2\leq 2\|f-h\|_2+\|P_nh-h\|_2,
$$

故仍有 $P_nf\to f$ 于 $L^2$。

设 $\mathcal X_n$ 是来自第 $n$ 层的 $2^n$ 个特征标组成的集合。不同的 $\chi,\psi\in\mathcal X_n$ 的积 $\chi\overline\psi$ 的积分，在全部 $2^n$ 个陪集上化为有限几何级数的平均，等于零。每个特征标自身的模恒等于一。于是它们构成 $2^n$ 维空间 $V_n$ 的一组标准正交基。

**定理 3.3（有限层傅里叶反演和 Plancherel 等式）。** 对 $f\in L^2(D,m)$，

$$
P_nf=\sum_{\chi\in\mathcal X_n}\widehat f(\chi)\chi,\qquad
\|f\|_2^2=\sum_{\chi\in\widehat D}|\widehat f(\chi)|^2.
$$

有限层和趋于 $f$ 于 $L^2$，若 $f$ 连续则一致收敛。任意平方可和的复系数族都是唯一一个 $L^2$ 元素的傅里叶系数。

**证明。** $m$ 为概率测度，故 $L^2\subseteq L^1$，变换已经定义。对 $\chi\in\mathcal X_n$，投影性质给出 $\langle P_nf,\chi\rangle=\langle f,\chi\rangle$，从 $V_n$ 的有限正交展开得到第一式。其平方范数等于 $\sum_{\mathcal X_n}|\widehat f|^2$。上面的投影收敛证明给出 $\|P_nf\|_2^2\to\|f\|_2^2$，命题 3.2 则说明这些递增的频率集合穷尽对偶群，于是第二式成立。反过来，给定平方可和系数，把它们按 $\mathcal X_n$ 合成有限和。正交性使相邻层之间及任意远两层之间的距离平方等于对应新增频率的模平方和，因此得到 $L^2$ 中的 Cauchy 列。其极限的每个傅里叶系数由内积连续性取回。等式又保证该极限唯一。$\square$

例如，偶数层陪集 $U_1$ 的指示函数是 $(1+e(x_1/2))/2$。它在偶数点为一，在奇数点为零，后一频率的作用刚好是消去奇数点的常量项。更细的层会改变可表达的函数族，但这两个频率的归一化保持不变。

## 习题

<div data-mb-exercise="lca-03-subgroup-indicator">

**3.1　小邻域的频谱。** 求 $\mathbf 1_{U_n}$ 的全部傅里叶系数，其中 $n\geq1$。说明它为何等于 $2^{-n}\sum_{\chi\in\mathcal X_n}\chi$，并直接验证两边在 $U_n$ 外均为零。

</div>

<div data-mb-exercise="lca-03-first-visible-level">

**3.2　频率在哪一层第一次出现。** 求 $x\mapsto e(6x_4/16)$ 的最小可见层及它在对偶群中的阶。解释一般地频率 $j/2^n$ 的最小可见层与其既约分母的关系，其中恒一特征标允许在第零层出现。

</div>

<div data-mb-exercise="lca-03-four-point-spectrum">

**3.3　四个余数的实际计算。** 令 $f(x)=\mathbf 1_{\{x_2=1\}}+2\mathbf 1_{\{x_2=3\}}$。求四个第 $2$ 层的系数，说明其余系数为零，再用这些系数算出 $\|f\|_2^2$，与直接积分比较。

</div>

<div data-mb-exercise="lca-03-nested-projections">

**3.4　先细后粗与先粗后细。** 证明 $P_nP_k=P_kP_n=P_{\min(n,k)}$。若 $f$ 关于度量 $d$ 为 $L$-Lipschitz，求一个显式的一致误差上界。

</div>

<div data-mb-exercise="lca-03-discontinuous-cylinders">

**3.5　为什么 $L^2$ 收敛容许跳变。** 令 $f$ 在壳 $U_k\setminus U_{k+1}$ 上等于 $1$ 当 $k$ 为偶数，等于 $0$ 当 $k$ 为奇数，并令 $f(0)=0$。求 $P_nf(0)$ 随 $n$ 奇偶的两个值，说明 $P_nf$ 无法一致收敛于 $f$，尽管平方可积意义下收敛。

</div>
