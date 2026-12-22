# 第四章　连续周期胞中的变分正确子与通量界

第二章的分层介质可以把穿层通量写成常数，把沿层通量留在各自的材料里。换成导热方向也随位置变化的材料，这两种通量往往混在一起，不能再从一个方向上的守恒直接猜出所有斜率。不过，第三章电阻网中的办法仍然可用：给定平均降或平均梯度，让各处的局部起伏自行调整，并比较调整以前和以后的耗散。连续情形首先要保证这个最小值真的取得，然后才能问两件较实用的事：只知道材料矩阵的算术平均与逆矩阵的平均，可以把有效矩阵夹在哪个范围？若手边给的是平均通量而不是平均梯度，需要解哪一个变分问题？

## 4.1 周期梯度与零均值空间

取空间维数 $d\ge1$，单位胞 $Y=(0,1)^d$。以下 $y$ 是胞内坐标，$\langle g\rangle=\int_Y g(y)\,\mathrm dy$ 表示胞平均（因为 $|Y|=1$）。对向量或矩阵逐分量取平均。和定义 2.1 一样，$H^1_{\rm per}(Y)$ 是全空间光滑 $\mathbb Z^d$ 周期函数在 $Y$ 上的限制的 $H^1(Y)$ 闭包。令
$$
\mathcal V=\{v\in H^1_{\rm per}(Y):\langle v\rangle=0\}.
$$
系数 $A:\mathbb R^d\to\mathbb R^{d\times d}$ 可测、$\mathbb Z^d$ 周期、几乎处处对称。假设存在常数 $0<\lambda\le\Lambda<\infty$，使几乎每个 $y$ 对所有 $\xi\in\mathbb R^d$ 都有
$$
\lambda|\xi|^2\le \xi\cdot A(y)\xi\le\Lambda|\xi|^2 .
$$
因此 $A(y)$ 可逆，且 $A$、$A^{-1}$ 几乎处处有统一算子范数界。边界上的零测集不影响定义，也不要求材料跨界面连续。

**引理 4.1（胞平均与梯度控制）。** 每个 $v\in H^1_{\rm per}(Y)$ 满足 $\langle\nabla v\rangle=0$。对边长为 $h>0$ 且边与坐标轴平行的开立方体 $K$，记 $\bar v_K=|K|^{-1}\int_K v$。对光滑到 $K$ 的闭包的实函数 $v$，有
$$
\|v-\bar v_K\|_{L^2(K)}\le \sqrt d\,h\|\nabla v\|_{L^2(K)} .
$$
此估计也传给在 $H^1(K)$ 范数下可由这些函数逼近的函数。特别地，$\mathcal V$ 以 $\|\nabla v\|_{L^2(Y)}$ 为范数是完备的。

**证明。** 周期光滑函数的每个偏导在相应坐标上一段积分是相对两面的函数值之差，因周期性等于零；对光滑周期逼近取极限得到第一式。

先在长度 $h$ 的一维区间 $I$ 上证明平均估计：由微积分基本定理及 Cauchy–Schwarz，
$$
|g(t)-g(s)|\le \sqrt h\,\|g'\|_{L^2(I)}.
$$
对 $s$ 取平均再对 $t$ 积分平方，得 $\|g-\bar g_I\|_{L^2(I)}\le h\|g'\|_{L^2(I)}$。在 $K$ 上用 $M_i$ 表示只沿第 $i$ 个坐标取区间平均，根本不对其他坐标取平均。Fubini 定理给 $\|(I-M_i)v\|_2\le h\|\partial_i v\|_2$，而 Cauchy–Schwarz 保证 $\|M_i f\|_2\le\|f\|_2$。将
$$
v-\bar v_K=\sum_{i=1}^d M_1\cdots M_{i-1}(I-M_i)v
$$
的各项按三角不等式估计，再用 $\sum_i\|\partial_i v\|_2\le\sqrt d\|\nabla v\|_2$，得到所列不等式。平均算子和各偏导数在 $H^1$ 收敛下连续，故不等式传给所述闭包。对 $\mathcal V$，$h=1$ 且 $\langle v\rangle=0$，所以梯度范数与 $H^1(Y)$ 范数等价；$\mathcal V$ 是后者的闭子空间，因而在梯度范数下也完备。

## 4.2 在平均梯度不变的前提下减少能量

给定梯度方向 $p\in\mathbb R^d$，采用仿射项加起伏 $p\cdot y+v(y)$。由引理 4.1，无论选取哪个 $v\in\mathcal V$，$\langle p+\nabla v\rangle=p$。本章记通量为 $A(p+\nabla v)$；若作为热流解释，物理热流是它的相反数，与第二章记号一致。

**定理 4.2（正确子、弱守恒和有效矩阵）。** 对上述每个 $p$，能量
$$
\mathcal E_p(v)=\langle (p+\nabla v)\cdot A(p+\nabla v)\rangle,\qquad v\in\mathcal V
$$
存在唯一极小点 $\chi_p$，称为该方向的正确子。它恰由零均值及弱胞方程
$$
\big\langle A(p+\nabla\chi_p)\cdot\nabla\varphi\big\rangle=0
\qquad(\varphi\in H^1_{\rm per}(Y))
$$
刻画。令 $q_p=A(p+\nabla\chi_p)$，存在唯一矩阵 $A_{\rm hom}$ 满足 $A_{\rm hom}p=\langle q_p\rangle$。该矩阵对称正定，且对任意 $p,r\in\mathbb R^d$，
$$
r\cdot A_{\rm hom}p
=\big\langle(r+\nabla\chi_r)\cdot A(p+\nabla\chi_p)\big\rangle,\qquad
\min_{v\in\mathcal V}\mathcal E_p(v)=p\cdot A_{\rm hom}p .
$$

**证明。** 记 $E_*$ 为能量下确界。由非负性以及 $v=0$ 的试探，它有限。对极小化序列 $(v_n)$，展开平方有
$$
\mathcal E_p((v_n+v_m)/2)
=\frac{\mathcal E_p(v_n)+\mathcal E_p(v_m)}2
-\frac14\big\langle\nabla(v_n-v_m)\cdot A\nabla(v_n-v_m)\big\rangle .
$$
左侧至少为 $E_*$；故椭圆下界迫使 $(v_n)$ 在梯度范数下 Cauchy。由引理 4.1，极限 $\chi_p\in\mathcal V$，而 $A$ 有界让能量随梯度的 $L^2$ 收敛而连续，所以取得最小值。沿任一零均值方向作变分给出胞方程；测试函数减去其常数均值不改变梯度，故方程也对 $H^1_{\rm per}$ 中所有函数成立。反过来，若 $\chi_p$ 满足该方程，
$$
\mathcal E_p(v)-\mathcal E_p(\chi_p)
=\langle\nabla(v-\chi_p)\cdot A\nabla(v-\chi_p)\rangle.
$$
这里交叉项因胞方程为零。由椭圆性和零均值 Poincaré 不等式，右边为零仅当 $v=\chi_p$，故极小点唯一。

胞方程及均值约束都对 $(p,\chi_p)$ 线性，因此 $p\mapsto\chi_p$ 线性；平均通量也线性，定义了矩阵。用 $\chi_r$ 在 $p$ 的胞方程中测试，给出所列双线性式，$A$ 的对称性使右式对 $p,r$ 对称。取 $r=p$ 得能量公式。最后，$\langle\nabla\chi_p\rangle=0$，所以 $\langle|p+\nabla\chi_p|^2\rangle=|p|^2+\langle|\nabla\chi_p|^2\rangle\ge |p|^2$，从而 $p\cdot A_{\rm hom}p\ge\lambda|p|^2$。这既给出正定性，也说明有效系数没有丢掉原本的统一椭圆下界。

## 4.3 算术上界、矩阵调和下界与对偶问题

同一组材料即使有同样的平均矩阵，实际的连接方向不同，正确子也可能不同。两种简单的胞平均可以给出界，但不能代替胞方程。这里将这些界写成对每个给定方向都能检查的能量不等式。

**命题 4.3（用胞平均夹住有效能量）。** 对任意 $p\in\mathbb R^d$，
$$
p\cdot(\langle A^{-1}\rangle)^{-1}p
\le p\cdot A_{\rm hom}p\le p\cdot\langle A\rangle p .
$$
右侧等号当且仅当 $\chi_p=0$；左侧等号当且仅当 $q_p$ 几乎处处等于常向量。

**证明。** 用 $v=0$ 作试探得到上界；由定理 4.2 的唯一极小性，取等价于它已是正确子。证明下界时记 $K=(\langle A^{-1}\rangle)^{-1}$，它存在且正定，因为 $A^{-1}$ 有统一正下界。对任取的 $v\in\mathcal V$，令 $g=p+\nabla v$、$\ell=Kp$。由 $\langle g\rangle=p$，配方给出精确恒等式
$$
\langle g\cdot A g\rangle-p\cdot Kp
=\langle(g-A^{-1}\ell)\cdot A(g-A^{-1}\ell)\rangle\ge0.
$$
取 $g=p+\nabla\chi_p$ 得左界。如果取等，椭圆性迫使 $g=A^{-1}\ell$，所以 $q_p=\ell$。反之，若 $q_p$ 是常向量 $\ell_0$，则 $g=A^{-1}\ell_0$，取平均得到 $\ell_0=Kp$，故配方后的余量为零。

**定理 4.4（固定平均通量的互补能量）。** 给定 $\ell\in\mathbb R^d$，定义允许的通量集合为
$$
\mathcal Q_\ell=\{q\in L^2(Y;\mathbb R^d):\ \langle q\rangle=\ell,\quad
       \langle q\cdot\nabla\varphi\rangle=0\ \text{对所有 }\varphi\in H^1_{\rm per}(Y)\}.
$$
对 $q$ 均作周期延拓。则 $q\mapsto\langle q\cdot A^{-1}q\rangle$ 在 $\mathcal Q_\ell$ 中有唯一极小点 $q_p$，其中 $p=A_{\rm hom}^{-1}\ell$，且
$$
\min_{q\in\mathcal Q_\ell}\langle q\cdot A^{-1}q\rangle
=\ell\cdot A_{\rm hom}^{-1}\ell .
$$

**证明。** 由定理 4.2，$q_p$ 满足弱守恒且平均为 $\ell$。对任一允许的 $q$，令 $d_q=q-q_p$，它平均为零且弱守恒。于是
$$
\langle d_q\cdot A^{-1}q_p\rangle
=\langle d_q\cdot(p+\nabla\chi_p)\rangle=0 .
$$
展开两个通量的互补能量之差，只剩 $\langle d_q\cdot A^{-1}d_q\rangle$，因为 $A^{-1}$ 正定，它非负且仅在 $q=q_p$ 时为零。最小值是 $\langle q_p\cdot(p+\nabla\chi_p)\rangle=\ell\cdot p$，再次用胞方程消掉正确子的梯度项，得到公式。对偶问题的约束是守恒和平均通量，不是要求通量本身就是某个梯度。

## 4.4 当层内矩阵本身带有交叉项

**例题 4.5（平均矩阵对角，有效矩阵却不是）。** 在 $d=2$，取
$$
A(y_1)=\begin{pmatrix}a(y_1)&b(y_1)\\ b(y_1)&c(y_1)\end{pmatrix},
$$
各分量均为有界周期函数且满足本章椭圆性。记 $H=\langle a^{-1}\rangle^{-1}$、$B=\langle b/a\rangle$、$D=\langle c-b^2/a\rangle$。则
$$
A_{\rm hom}=\begin{pmatrix}H&HB\\ HB&D+HB^2\end{pmatrix}.
$$

**解。** 对 $p=(p_1,p_2)$，令第一通量分量恒为 $J=H(p_1+Bp_2)$。所需的实际梯度取为
$$
g_1(y)=\frac{J-b(y_1)p_2}{a(y_1)},\qquad g_2(y)=p_2 .
$$
因为 $\langle g_1\rangle=p_1$，函数 $g_1-p_1$ 有周期原函数。按定理 2.4 证明中的做法，先逼近这个零均值导数再积分，即可得到属于 $\mathcal V$ 的正确子候选。对应通量是 $(J,(b/a)J+(c-b^2/a)p_2)$，其第一项为常数，第二项只依赖 $y_1$，所以由周期积分抵消满足弱胞方程。由唯一定理取平均即得矩阵。若两半材料依次为
$$
\begin{pmatrix}2&1\\1&2\end{pmatrix},\qquad
\begin{pmatrix}4&-1\\-1&3\end{pmatrix},
$$
则 $\langle A\rangle=\operatorname{diag}(3,5/2)$，但 $H=8/3,\ B=1/8,\ D=17/8$，故 $A_{\rm hom}$ 的两个非对角项都是 $1/3$。交叉项的算术平均为零没能保证它们的有效响应为零，因为穿层梯度还要随 $1/a$ 调整。

本章的周期胞方程和变分能量的背景可对照 Grégoire Allaire 的 [周期均匀化讲义](https://www.cmap.polytechnique.fr/~allaire/homog/lect1.pdf) 第 1.2 节。以下各式没有依赖系数光滑性；本章只建立有效矩阵本身，尚未用它替代整个有限区域的微观方程。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1。** 设 $d=2$、$A(y)=\operatorname{diag}(a(y_2),c(y_1))$，其中 $a,c$ 为一维可测周期函数并具有统一正上下界。证明对所有 $p$ 都有 $\chi_p=0$，因而 $A_{\rm hom}=\langle A\rangle$。给一个非恒定例子，说明算术上界对所有方向取到，并不要求 $A$ 恒定。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2。** 在例题 4.5 的矩阵分层设定中，将周期内的材料改为 $\begin{pmatrix}3&1\\1&1\end{pmatrix}$ 占前 $1/3$、$\begin{pmatrix}1&-1\\-1&3\end{pmatrix}$ 占后 $2/3$。求有效矩阵。对 $p=(1,1)$，分别算两层的梯度与通量，并检查平均梯度与界面的法向守恒。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3。** 设周期系数 $A,\widetilde A$ 都满足同样的 $\lambda,\Lambda$ 界。若对几乎每点、每个 $p$ 有 $p\cdot A(y)p\le p\cdot\widetilde A(y)p$，证明对有效矩阵也有此方向不等式。一般情况下令 $\delta=\operatorname*{ess\,sup}_y\|A(y)-\widetilde A(y)\|_{\rm op}$，证明
$$
\|A_{\rm hom}-\widetilde A_{\rm hom}\|_{\rm op}\le(\Lambda/\lambda)\delta .
$$

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4。** 设 $R$ 是带符号的坐标置换矩阵，即每行、每列恰有一个非零项且其值为 $\pm1$。证明 $\widetilde A(y)=R^{\mathsf T}A(Ry)R$ 的有效矩阵为 $R^{\mathsf T}A_{\rm hom}R$。在 $d=2$ 中，若 $A(y)=a(y)I$ 且 $a$ 在绕原点转 $90^\circ$ 后不变，证明 $A_{\rm hom}$ 是单位矩阵的标量倍数。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5。** 沿用例题 4.5 末尾的等厚矩阵双层板。固定平均通量 $\ell=(1,0)$，求定理 4.4 的极小通量在各层的值及最小互补能量，并与直接采用常通量试探 $q=\ell$ 的能量比较。

</div>
