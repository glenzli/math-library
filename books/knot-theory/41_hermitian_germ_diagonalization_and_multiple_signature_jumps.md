# 第四十一章　Alexander 多项式在单位圆上有重根时，签名究竟会怎样跳

单位圆上单个 Alexander 根如果是单根，Levine–Tristram 签名一定跳变两格。但是重根不再能用行列式是否变号来一眼判断：两个特征方向可能同时反号而彼此抵消，一个方向也可能只在偶数阶触及零点后返回原符号。我们将针对一个实参数的解析 Hermitian 矩阵作局部合同消元，把各种零方向化为带符号的参数幂。这样不仅能算签名是否跳，还能区分根的重数、零指标以及根处读数与两侧平均的差异。

## 41.1 单位圆附近的实参数问题

沿用[第十章](10_levine_tristram_signatures_and_jumps.md)的记号。设 $V$ 是 $2g$ 阶整系数 Seifert 矩阵，单位复数 $\omega\ne1$ 处定义

$$
H_V(\omega)=(1-\overline\omega)V+(1-\omega)V^{\mathsf T}.
$$

对一个固定单位圆点 $\omega_0=e^{i\theta_0}\ne1$，取实局部参数 $s$，令 $\omega(s)=\omega_0 e^{is}$，$H(s)=H_V(\omega(s))$。这是一族对实数 $s$ 取 Hermitian 值的解析矩阵。由 $H_V(\omega)=(1-\overline\omega)(V-\omega V^{\mathsf T})$，其行列式在该点的消失阶等于 Alexander 多项式在 $\omega_0$ 的根重数（非零乘子不改变阶，$d\omega/ds$ 非零）。

因 Alexander 多项式不恒零，充分小的穿孔邻域 $s\ne0$ 中 $H(s)$ 非奇异；但 $s=0$ 可能有多个零方向及高阶消失。我们要处理的是这个解析矩阵族，不需要预先假设已选择解析特征向量。

## 41.2 解析局部环与最小阶主元

记 $R=\mathbb C\{s\}$ 为零点附近收敛幂级数（解析芽）的局部环；对合为系数共轭，固定形式变量 $s$，因此对实 $s$ 它恰与复数共轭相容。记矩阵的共轭转置为 $*$。每个非零 $f\in R$ 唯一写为 $s^k u(s)$，其中 $k\ge0$，$u(0)\ne0$；称 $k$ 为消失阶 $\operatorname{ord}_s f$，令零函数的阶为无穷。$R$ 的单位恰为零点非零的函数，若 $f$ 的阶不小于非零 $g$ 的阶，则 $f/g$ 仍在 $R$ 中。

对任意 Hermitian 矩阵芽 $H=H^*$ 且 $\det H\not\equiv0$，令 $k$ 为它全部非零条目的最小消失阶，写 $H=s^k H_0(s)$，其中 $H_0(0)$ 是非零 Hermitian 矩阵。存在常向量 $v\in\mathbb C^n$ 使 $v^*H_0(0)v\ne0$：否则由 Hermitian 极化恒等式会迫使所有配对为零。取常可逆基变换使第一列为 $v$，便使新矩阵左上条目 $h$ 恰好阶为 $k$。其余条目仍都至少为 $k$ 阶，因此可以写

$$
H=\begin{pmatrix}h&a^*\\a&B\end{pmatrix},
\qquad T=\begin{pmatrix}1&-h^{-1}a^*\\0&I\end{pmatrix}.
$$

由于 $h$ 为实系数芽，$a^*/h$ 的每个条目解析，$T\in\operatorname{GL}_n(R)$；直接计算得

$$
T^*HT=\begin{pmatrix}h&0\\0&B-ah^{-1}a^*\end{pmatrix}.
\tag{41.1}
$$

Schur 补仍是解析 Hermitian，且其行列式不恒为零。这里选取的是所有条目中最小阶的主元，而非任意一个可能消失更快的对角项；这一选择避免除法产生极点。重复这个有限尺寸的消元过程，即得 Hermitian 对角芽，每个非零对角元为 $s^{k_i}u_i(s)$。其中 $u_i(s)$ 实解析，$u_i(0)\ne0$。取 $\varepsilon_i=\operatorname{sgn}u_i(0)$，$\varepsilon_i u_i(s)$ 在实参数小邻域严格正，有非零的实解析平方根（可在非零常数项附近用 binomial 级数）。再按各对角项乘该平方根的倒数作合同，最终得到

$$
\boxed{P^*H(s)P=\operatorname{diag}(\varepsilon_i s^{k_i}),\qquad
P\in\operatorname{GL}_n(R),\quad \varepsilon_i\in\{+1,-1\}.}
\tag{41.2}
$$

此处是合同而非相似：它保持二次型惯性，并不要求右边对角项成为原矩阵的实际特征值函数。对角项的参数幂读数已经足够得到所有局部签名。

## 41.3 消失阶怎样记录根重数与核

从 (41.2) 立刻有

$$
\operatorname{ord}_s\det H=\sum_i k_i,\qquad
\dim\ker H(0)=\#\{i:k_i>0\}.
\tag{41.3}
$$

因此行列式根重数至少为根处的零指标，但一般不等。还可从所有阶的子式独立地恢复 $k_i$ 的无序列表。置 $d_r$ 为全部非零 $r$ 阶子式的最小消失阶（$d_0=0$）。可逆解析行列变换保持由 $r$ 阶子式生成的理想：Cauchy–Binet 公式将新子式写成旧子式的解析系数组合，逆变换给反向包含。故 $d_r$ 在这样的变换下不变。

在 (41.2) 的对角式上，若按 $k_1\le\cdots\le k_n$ 排序，则

$$
d_r=k_1+\cdots+k_r,\qquad k_r=d_r-d_{r-1}.
\tag{41.4}
$$

所以这些消失阶不是消元主元选择的偶然产物。至于同一阶中正负符号的组合，我们将在下一章用局部链接配对的剩余形式给出内在定义。

## 41.4 重根处的全部签名读数

令 $\sigma_0$ 为 $s=0$ 的实际签名，$\sigma_-$、$\sigma_+$ 为邻近负、正参数处的签名。由 (41.2)，$k_i=0$ 的项在两边和根处符号均为 $\varepsilon_i$，而 $k_i>0$ 的项只有去掉根点才出现符号；$k_i$ 奇时穿越零点变号，偶时两侧同号。因此

$$
\begin{aligned}
\sigma_0&=\sum_{k_i=0}\varepsilon_i,\\
\sigma_+&=\sigma_0+\sum_{k_i>0}\varepsilon_i,\\
\sigma_-&=\sigma_0+\sum_{k_i>0}(-1)^{k_i}\varepsilon_i .
\end{aligned}
$$

特别

$$
\boxed{\sigma_+-\sigma_-=2\sum_{k_i\ {\rm odd}}\varepsilon_i,\qquad
\frac{\sigma_++\sigma_-}{2}-\sigma_0
=\sum_{\substack{k_i>0\\ k_i\ {\rm even}}}\varepsilon_i.}
\tag{41.5}
$$

这是单根跳跃公式的精确重根推广。偶阶零方向虽不引起两侧差，却可能使根处的矩阵签名偏离两侧平均；而多个奇阶方向的跳跃可以相消。还可直接由 (41.3) 看出，签名跳的绝对值不超过两倍零方向数；单根时唯一正阶指数必为一，所以必跳两格，根处读数为平均。

例如对解析 Hermitian 形式 $\operatorname{diag}(1,s^2,-s^3)$，根重数五、零指标二；负侧签名三，正侧签名一，根处签名一。两侧相差负二，但平均为二（不等于实际根处一），因为偶阶正方向只在根点消失。这个例子说明一般解析形式的机制，并不把任意解析对角芽直接宣称为某个 Seifert 矩阵必然能实现的模型。

## 41.5 三叶结的连通和给出真正的重根例子

取第九章约定的三叶结矩阵

$$
V_T=\begin{pmatrix}-1&1\\0&-1\end{pmatrix},\qquad
D_T(t)=t^2-t+1.
$$

在 $\omega_0=e^{i\pi/3}$，记 $\rho=2-2\cos\theta$。由第十章的计算，$\det H=\rho(\rho-1)$，$\operatorname{tr}H=-2\rho$。当 $\theta$ 从稍小于 $\pi/3$ 走到稍大于它时，签名从零变为负二，根点为负一；根为单根，对应唯一消失的对角项 $-s$（经解析合同归一化）。镜像因签名取负，对应 $+s$。

现在取 $r$ 个该三叶结与 $q$ 个镜像作连通和，$r,q$ 为非负整数且和正。Seifert 矩阵块直和，各局部形式也直和。所以在这一单位圆点，Alexander 根重数和零指标均为 $r+q$，全部正阶项指数一，但其符号分别为 $r$ 个负、$q$ 个正。由 (41.5)，

$$
\sigma_- = 0,\qquad
\sigma_+ = -2r+2q,\qquad
\sigma_0 = -r+q .
$$

所以根的重数完全相同、甚至全部局部指数都是一时，仍可以有不同跳跃，乃至无跳跃。这为下一章用配对读取这些符号提供了直接的必要性。

## 习题

<div data-mb-exercise="ch41-ex01">

**练习 41.1。** 对 Hermitian 芽 $H(s)=\begin{pmatrix}0&s\\s&s^2\end{pmatrix}$，选常主元变换后作解析合同消元，得到消失阶与符号；求两侧及根处签名。

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2。** 对 $H(s)=\operatorname{diag}(-1,s^2,-s^2,s^3)$，求根重数、零指标、两侧签名以及根处签名；比较根处与两侧平均。

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3。** 若一个三阶 Hermitian 解析芽的各阶非零子式最小阶分别是 $d_1=0,d_2=2,d_3=5$，求消失阶列表与根处零指标。仅凭它们可否确定跳的符号？

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4。** 令 $J$ 为三叶结的三次连通和再连通一个镜像。在 $\omega_0=e^{i\pi/3}$ 求根重数、零指标和三处签名读数，再以两个三叶结与两个镜像作比较。

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5。** 若在某单位圆根处行列式消失阶为二且零指标恰为一，证明两边签名相同，并说明根处签名相对两侧读数的可能差值。

</div>

[查看本章题解](SOLUTIONS.md#第四十一章)
