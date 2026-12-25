# 第八章　紧 Green 算子与 Dirichlet 谱

上一章给定一份力，就求垫片上各处的响应。本章把问题反过来：是否有一种形状，加上与自己成比例的力之后，得到的响应仍是自己的一份缩放？若有，就能像展开三角级数那样，把任意平方可积的数据分解成许多种这样的形状。区别在于，这里没有平移对称性可直接猜出正弦函数。我们先让能量空间嵌入带测度的平方可积空间，再从已经构造好的 Green 算子中抽出一套正交谱，并给出不需要预先知道特征函数的变分公式。

## 8.1　给垫片一个质量测度

继续使用 $K,V_m,F_w,E,\mathcal F_0$，写 $K_w=F_w(K)$。从一列独立均匀的符号 $I_1,I_2,\ldots\in\{0,1,2\}$ 取地址。这些符号的概率空间由有限字母乘积构造给出。见[《测度与积分》第五十八章](https://github.com/glenzli/math-library/blob/main/books/measure-and-integration/58_consistent_finite_cylinders_and_infinite_product_measures.md)。

对固定地址 $i=(i_1,i_2,\ldots)$，紧集 $K_{i_1\cdots i_m}$ 递减、非空，直径至多为 $2^{-m}$。它们相交于唯一一点 $\pi(i)$。两个地址若共享 $m$ 位前缀，其像的距离至多为 $2^{-m}$，所以地址映射 $\pi$ 在积拓扑中连续。记 $\mu$ 为 $X=\pi(I_1,I_2,\ldots)$ 的概率分布，这就是练习 7.4 使用的等权质量测度。

固定 $x\in K$。每级至多有两个胞元含 $x$。第一级的三对相交各在一个不同的共有角。若某一级有两个含 $x$ 的胞元，那么 $x$ 是双方的角，各自只有一个子胞元保留它。若只有一个，下一层在其内部也至多有两个子胞元含 $x$。因此 $\mathbb P(X=x)\le 2\cdot 3^{-m}$ 对每个 $m\ge1$ 成立，故每个单点的质量为零。

给定前缀 $w$，后续的各位仍独立均匀，所以 $X$ 的条件分布是由 $F_w$ 将 $\mu$ 推前所得的分布。同级其他前缀只可能在共有角将质量送入 $K_w$，而这些角没有质量。因此对任意 $f\in L^1(K,\mu)$，
$$
\int_{K_w} f\,d\mu=3^{-m}\int_K f(F_w x)\,d\mu(x).
\tag{8.1}
$$
取 $f=1$ 得 $\mu(K_w)=3^{-m}$。每个非空相对开集包含充分小的一个胞元，因此 $\mu$ 有全支撑。特别地，连续函数若在 $L^2(K,\mu)$ 中等于零，必逐点等于零。

在第 $m$ 级每个胞元任选一个角 $a_w\in F_w(V_0)$，以权 $3^{-m}$ 计入求积。对连续函数 $f$，记它的连续模为 $\omega_f(r)=\sup\{|f(x)-f(y)|:x,y\in K,\ |x-y|\le r\}$。把积分按胞元分开，在每个胞元内比较 $f(x)$ 与 $f(a_w)$，得到
$$
\left|\int_K f\,d\mu-3^{-m}\sum_{|w|=m}f(a_w)\right|
\le\sum_{|w|=m}\mu(K_w)\,\omega_f(2^{-m})
=\omega_f(2^{-m}).
$$
若同一个顶点被多个胞元选中，就把相应的权相加。对 Lipschitz 函数，求积误差至多为 Lipschitz 常数的 $2^{-m}$ 倍。同一组离散概率测度因而对所有连续测试函数收敛到 $\mu$。

记 $H=L^2(K,\mu;\mathbb R)$，用 $\langle\cdot,\cdot\rangle_2$ 表示内积。$\mathcal F_0$ 在 $H$ 中稠密：紧度量空间上连续函数在 Borel 概率的 $L^2$ 中稠密；先将连续函数乘以 $\min(1,\operatorname{dist}(x,V_0)/\varepsilon)$，由于 $\mu(V_0)=0$，当 $\varepsilon\downarrow0$ 时这对 $L^2$ 的改动任意小。所得函数有零边值，再用第五章的分块调和函数一致逼近即得。

**命题 8.1（紧嵌入）。** 把 $\mathcal F_0$ 赋予范数 $\sqrt{E(f)}$，则包含映射 $J:\mathcal F_0\hookrightarrow H$ 有界且紧。

**证明。** 第六章的点值估计给 $\|Jf\|_2\le\|f\|_\infty\le C_0\sqrt{E(f)}$。记 $H_m f$ 为保留 $V_m$ 读数的分块调和逼近。由调和正交性，$E(f-H_m f)\le E(f)$；差在 $V_m$ 上为零，在每个胞元内使用角点估计可得
$$
\|f-H_m f\|_2\le\|f-H_m f\|_\infty
 \le C_0\rho^m\sqrt{E(f)},\qquad \rho=\sqrt{3/5}.
\tag{8.2}
$$
而 $JH_m$ 的像有限维，故 $J$ 是有限秩算子的算子范数极限，因而紧。具体说，单位能量球的像可由 $JH_m$ 的有界有限维像加上半径 $C_0\rho^m$ 的误差逼近；后者任意小，前者可用有限个小球覆盖。

## 8.2　从解弱方程得到一个谱

对 $f\in H$，由弱 Dirichlet 问题处理有限测度 $f\mu$，记其零边界解为 $Gf$：
$$
E(Gf,v)=\langle f,v\rangle_2\quad(v\in\mathcal F_0).
\tag{8.3}
$$
这里将 $Gf$ 看成连续函数或者其 $H$ 等价类都可以。测度 $f\mu$ 有限，因为 $\mu$ 是概率且 $f\in L^2$。

**定理 8.2（Dirichlet 谱基）。** 算子 $G:H\to H$ 紧、自伴、非负且单射。存在 $H$ 的正交归一基 $(\phi_j)_{j\ge1}$，均在 $\mathcal F_0$ 中，以及按重数递增排列的 $0<\lambda_1\le\lambda_2\le\cdots\to\infty$，使
$$
G\phi_j=\lambda_j^{-1}\phi_j,\qquad
E(\phi_j,v)=\lambda_j\langle\phi_j,v\rangle_2\quad(v\in\mathcal F_0).
\tag{8.4}
$$
此外，$u\in H$ 能取一个 $\mathcal F_0$ 中的代表，当且仅当
$\sum_j\lambda_j|\langle u,\phi_j\rangle_2|^2<\infty$；此时该和等于 $E(u)$。

**外部输入。** 使用紧自伴算子的谱定理：非零谱由有限重数特征值组成，只可积于零；其特征向量可取为核的正交补的一组正交归一基。

**证明。** 取 $v=Gf$ 并用 (8.3) 和命题 8.1，有 $\sqrt{E(Gf)}\le C_0\|f\|_2$，零能量时也成立。故 $f\mapsto Gf$ 先有界到能量空间，再经紧包含 $J$，作为 $H$ 上算子是紧的。又
$$
\langle f,Gg\rangle_2=E(Gf,Gg)=\langle g,Gf\rangle_2,
\qquad \langle f,Gf\rangle_2=E(Gf)\ge0.
$$
若 $Gf=0$，(8.3) 给 $f$ 与稠密的 $\mathcal F_0$ 正交，故 $f=0$。$H$ 是无限维的：第 $m$ 层分块调和函数可独立指定所有内点读数，连续且 $\mu$ 全支撑使线性独立性在 $H$ 中保留，内点数随 $m$ 无界。谱定理因此给出正特征值序列趋零及完整正交基。因 $G\phi_j=\lambda_j^{-1}\phi_j$，特征函数可取 $G\phi_j$ 的连续倍数，再由 (8.3) 得弱等式。

在能量空间中，$\phi_j/\sqrt{\lambda_j}$ 正交归一，且与它们全部能量正交的 $v\in\mathcal F_0$ 同时在 $H$ 中与每个 $\phi_j$ 正交，故必为零。用这组能量基作 Parseval 展开，得证明中所说的等式。反过来，若加权平方和有限，$u$ 的有限谱和在能量范数中为 Cauchy，由完备性和连续包含得到 $\mathcal F_0$ 中的极限。该极限在 $H$ 的系数与 $u$ 一致，因此确实是 $u$ 的代表。

**推论 8.3（变分定值）。** 对 $j\ge1$，
$$
\lambda_j=\inf_{\substack{W\subseteq\mathcal F_0\\\dim W=j}}
           \ \max_{u\in W\setminus\{0\}}\frac{E(u)}{\|u\|_2^2}.
\tag{8.5}
$$

**证明。** 取前 $j$ 个特征函数所张空间，最大值恰为 $\lambda_j$。反过来，任意 $j$ 维 $W$ 含一个非零 $u$ 与前 $j-1$ 个特征函数 $H$ 正交。定理 8.2 的加权平方和给这个 $u$ 的比值至少为 $\lambda_j$。有限维单位球紧保证式中的最大值存在。

**例题 8.4（第一频率不会消失）。** 由 (8.5) 与 $\|u\|_2\le C_0\sqrt{E(u)}$，$\lambda_1\ge C_0^{-2}>0$。另一方面，取任意一级内点的帽函数 $\psi_{1,x}=H_1 e_x$，由 (8.5)，$\lambda_1\le E(\psi_{1,x})/\|\psi_{1,x}\|_2^2<\infty$。这两个界都无需显式算特征函数。弱边界条件进入了空间 $\mathcal F_0$；若把常数函数误放入其中，第一正界就会消失。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 证明 $|V_m|=(3^{m+1}+3)/2$，并求零外角值的 $m$ 级分块调和空间的维数。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 从 (8.3) 证明 $\|Gf\|_\infty\le C_0^2\|f\|_2$。若 $f\ge0$ 几乎处处，证明 $Gf\ge0$ 逐点成立，并解释这条性质和 $\langle f,Gf\rangle_2\ge0$ 的含义不同。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 对 $f\in H$ 写出 $Gf$ 的谱展开。证明截断在第 $m$ 项之后的一致误差不超过 $C_0\lambda_{m+1}^{-1/2}\|f\|_2$。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 将 (8.5) 的试探空间限制在 $m$ 级零边值分块调和空间，并记得到的值为 $\lambda_j^{(m)}$（只在维数至少为 $j$ 时定义）。证明 $\lambda_j^{(m)}$ 随 $m$ 不增且趋于 $\lambda_j$。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 若把能量整体乘 $c>0$、把质量测度整体乘 $d>0$，求新的特征值与新的正交归一特征函数；并写出相应 Green 解算子对同一平方可积函数的作用。

</div>

<div data-mb-exercise="ch08-ex06">

**练习 8.6。** 记 $\bar p=(p_0+p_1+p_2)/3$，$P$ 为从三个外角均匀选取的随机向量。用首个地址符号把 $X$ 写成两个独立向量的平均，求 $\mathbb E X$ 和 $\operatorname{Cov}(X)$。求积时总选 $a_w=F_w(p_0)$，设 $X_m=F_{I_1\cdots I_m}(p_0)$。计算 $\mathbb E X_m-\mathbb E X$，再给出一个线性测试函数，说明 Lipschitz 误差界的 $2^{-m}$ 不能普遍改成更快的阶。

</div>
