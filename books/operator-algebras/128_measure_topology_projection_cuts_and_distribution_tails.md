# 第一百二十八章　有限迹代数的测度收敛怎样由投影裁切来描述

经典概率论中，两个函数可以在概率意义下非常接近，即便它们的最大点值相差很大。对于有限迹 von Neumann 代数，投影承担了可测集合的角色，正算子的谱投影则描述其大小超过阈值的部分。但两个不交换的投影不再能逐点取交或并，因此要构造一个可靠的非交换测度拓扑，首先必须用迹控制投影的交并、右支撑和谱尾。本章证明这些基本不等式，再用它们比较两种测度小的定义，建立加法、伴随和乘法的裁切估计。这样才能在下一章中真正形成一个能够容纳无界元素的完成空间。

## 128.1　投影交并的迹控制

设 $M\subset B(H)$ 为非零 von Neumann 代数，$\tau$ 为忠实正规迹态。对投影 $e,f\in M$，$e\wedge f$ 为像空间交的正交投影，$e\vee f$ 为像空间之和闭包的正交投影；两者均属于 $M$（可用交换方的约化性证明）。

对任意 $x\in M$，极分解 $x=v|x|$ 的初始投影 $v^*v$ 是右支撑 $s_r(x)$，即 $\overline{\operatorname{ran}|x|}=(\ker x)^\perp$ 的投影；末投影 $vv^*$ 是左支撑 $s_\ell(x)$，即 $\overline{\operatorname{ran}x}$ 的投影。这两个支撑均属于 $M$，且由迹性质
$$
\tau(s_r(x))=\tau(v^*v)=\tau(vv^*)=\tau(s_\ell(x)).
$$

**命题 128.1（投影的迹维数公式）。** 对任意投影 $e,f\in M$，
$$
\tau(e\vee f)+\tau(e\wedge f)=\tau(e)+\tau(f).
\tag{128.1}
$$
特别地 $\tau(e\vee f)\le\tau(e)+\tau(f)$，以及
$$
\tau(1-e\wedge f)\le\tau(1-e)+\tau(1-f).
$$

**证明。** 考察 $x=(1-e)f$。它在 $fH$ 中的核恰为 $eH\cap fH$，在 $(1-f)H$ 中也为零，故 $s_r(x)=f-(e\wedge f)$。另一方面，$eH$ 与 $\overline{(1-e)fH}$ 正交，它们的直和等于 $\overline{eH+fH}$：因为 $f\xi=ef\xi+(1-e)f\xi$，两侧空间闭包相同。因此 $s_\ell(x)=(e\vee f)-e$。两支撑迹相等即 (128.1)。最后一个不等式可由对互补投影应用并投影界（$1-e\wedge f=(1-e)\vee(1-f)$）得到。证毕。

对于有限或可数个投影 $e_j$，反复用该界，并对递增的有限并或递减的有限交使用 $\tau$ 正规性，得
$$
\tau\left(\bigvee_j e_j\right)\le\sum_j\tau(e_j),
\qquad
\tau\left(1-\bigwedge_j e_j\right)\le\sum_j\tau(1-e_j).
$$
这些不等式扮演了概率中的并集上界，但没有要求投影之间可交换。

## 128.2　谱尾和裁切等价

对 $x\in M,\varepsilon>0$，定义其谱尾分布
$$
d_x(\varepsilon)=\tau(1_{(\varepsilon,\infty)}(|x|)).
$$
这相当于测量绝对值超过 $\varepsilon$ 的部分。用另一种方式定义测度邻域
$$
V(\varepsilon,\delta)=
\{x\in M:\exists e=e^2=e^*\in M,\ \|xe\|\le\varepsilon,\ \tau(1-e)\le\delta\},
$$
其中 $\varepsilon,\delta>0$。选择右侧裁切 $xe$ 的目的是仅在一个大投影的像空间内控制算子，而不是要求 $x$ 同该投影交换。

**定理 128.2（裁切与谱尾等价）。** 对所有 $x\in M$ 和 $\varepsilon,\delta>0$，
$$
x\in V(\varepsilon,\delta)\quad\Longleftrightarrow\quad
d_x(\varepsilon)\le\delta.
\tag{128.2}
$$

**证明。** 若尾部谱投影 $q=1_{(\varepsilon,\infty)}(|x|)$ 的迹不超过 $\delta$，取 $e=1-q$。由于 $e$ 与 $|x|$ 交换，且 $x^*x=|x|^2$，有 $\|xe\|=\||x|e\|\le\varepsilon$，迹缺口正是 $\tau(q)$，故属 $V$。

反向，设 $\|xe\|\le\varepsilon$、$\tau(1-e)\le\delta$。若非零 $\xi\in eH\cap qH$，则 $\|x\xi\|=\||x|\xi\|>\varepsilon\|\xi\|$，因为其非零谱测度支撑于 $(\varepsilon,\infty)$，严格大于阈值的平方几乎处处成立；这与 $\|xe\|\le\varepsilon$ 矛盾。所以 $e\wedge q=0$。由 (128.1)，$\tau(e\vee q)=\tau(e)+\tau(q)\le1$，故 $\tau(q)\le\tau(1-e)\le\delta$。证毕。

若 $x=v|x|$ 极分解，则 $1_{(\varepsilon,\infty)}(|x^*|)=v1_{(\varepsilon,\infty)}(|x|)v^*$，因为两算子的非零谱由部分等距识别。因此 $d_{x^*}(\varepsilon)=d_x(\varepsilon)$，得
$$
x\in V(\varepsilon,\delta)\quad\Longleftrightarrow\quad x^*\in V(\varepsilon,\delta).
$$
这里必须限定 $\varepsilon>0$，否则两支撑以外的零谱部分需要单独区分；对于非零尾部上述等式成立。

称序列 $x_n$ 在测度意义下趋向 $x$，若对每个 $\varepsilon,\delta>0$，最终有 $x_n-x\in V(\varepsilon,\delta)$。据 (128.2)，这等价于对每个 $\varepsilon>0$，$d_{x_n-x}(\varepsilon)\to0$。在交换代数 $L^\infty(\Omega,\mu)$、$\tau(f)=\int f\,d\mu$（概率测度）中，这正是经典依概率收敛。

## 128.3　加法与乘法的裁切控制

**命题 128.3（加法与乘法邻域）。** 若 $x\in V(\varepsilon,\delta)$、$y\in V(\eta,\gamma)$，则
$$
x+y\in V(\varepsilon+\eta,\delta+\gamma),
\qquad
xy\in V(\varepsilon\eta,\delta+\gamma).
\tag{128.3}
$$

**证明。** 选择投影 $e,f$，分别满足 $\|xe\|\le\varepsilon,\tau(1-e)\le\delta$ 及 $\|yf\|\le\eta,\tau(1-f)\le\gamma$。对加法，取 $p=e\wedge f$，则 $\|(x+y)p\|\le\|xp\|+\|yp\|\le\varepsilon+\eta$，迹缺口由命题 128.1 控制。

乘法时不能仅用交投影，因为 $y$ 可能把其像送到 $eH$ 以外。令 $z=(1-e)y$，右支撑 $r=s_r(z)$ 的迹等于左支撑的迹，而 $s_\ell(z)\le1-e$，故 $\tau(r)\le\delta$。取 $p=f\wedge(1-r)$，则 $\|yp\|\le\eta$、$\tau(1-p)\le\gamma+\delta$，且 $(1-e)yp=zp=0$，即 $yp=eyp$。于是
$$
\|xyp\|=\|xeyp\|\le\varepsilon\eta,
$$
得到乘法结论。证毕。

这条乘法估计的关键是用额外的右支撑裁切保证中间像进入前一个算子的有效区域。仅仅将两个投影交在一起而不检查中间像，会错误地把非交换乘法当成逐点乘法。

**推论 128.4（谱尾的加法与乘法界）。** 对 $\varepsilon,\eta>0$，
$$
d_{x+y}(\varepsilon+\eta)\le d_x(\varepsilon)+d_y(\eta),
\qquad
d_{xy}(\varepsilon\eta)\le d_x(\varepsilon)+d_y(\eta).
$$

**证明。** 对 $x,y$ 直接使用各自的谱裁切投影（迹缺口恰为相应尾部）。按命题 128.3 的构造得和与积的裁切，再由定理 128.2 的必要性得到两个界。即使某个尾部为零，也可直接用同样投影构造，无须把零当成邻域的正参数。证毕。

这些界可理解为非交换版本的“两个随机变量的和或积超过阈值，只能在至少一个因子超过其相应阈值的异常区域上发生”的迹估计，而不是事件集合的逐点并关系。

## 128.4　Lp 控制谱尾

**命题 128.5（非交换 Markov 不等式）。** 若 $1\le p<\infty$、$x\in M$、$\varepsilon>0$，则
$$
d_x(\varepsilon)\le\varepsilon^{-p}\|x\|_p^p.
$$

**证明。** 对 $q=1_{(\varepsilon,\infty)}(|x|)$，标量谱函数逐点满足 $\varepsilon^p 1_{(\varepsilon,\infty)}(s)\le s^p$；由同一正算子的谱演算，$\varepsilon^p q\le|x|^p$。取迹即得。证毕。

因此在 $M$ 中的 $p$ 范数收敛（有限指数）必推出测度收敛。算子范数收敛当然也推出，因为最终可以选裁切投影为单位。反向不成立：在交换概率空间 $[0,1]$ 上取 $x_n=n\,1_{[0,1/n]}$。固定 $\varepsilon>0$，最终 $d_{x_n}(\varepsilon)=1/n\to0$，但 $\|x_n\|_1=1$ 恒定，且 $\|x_n\|_\infty=n$ 发散。测度拓扑只要求误差出现的区域变小，不控制那个区域上值的大小。

## 习题

[查看本章题解](SOLUTIONS.md#第一百二十八章)

<div data-mb-exercise="ch128-ex01">

**练习 128.1（不对易的投影维数）。** 在 $M_2$ 的归一迹中，令 $e=E_{11}$、$f=vv^*$，$v=(1,1)^T/\sqrt2$。求 $e\wedge f,e\vee f$，验证迹维数公式，并说明为何 $ef$ 不是交投影。

</div>

<div data-mb-exercise="ch128-ex02">

**练习 128.2（严格谱阈值）。** 令 $x=\operatorname{diag}(4,2,1,0)$ 于 $M_4$，取归一迹。求 $d_x(2)$ 及对应的一个达到最小迹缺口的裁切；能否找到秩三投影 $e$ 使 $\|xe\|\le1$？给出理由。

</div>

<div data-mb-exercise="ch128-ex03">

**练习 128.3（乘法裁切的中间像）。** 于 $M_2$ 取 $x=2E_{11},y=E_{12}$，$e=E_{22},f=I_2$。计算 $\|xe\|,\|yf\|$，验证仅用 $e\wedge f$ 不能给出命题 128.3 中的乘积范数界，再用命题证明中的右支撑构造找出合适投影。

</div>

<div data-mb-exercise="ch128-ex04">

**练习 128.4（迹尾分布在伴随下保持）。** 取矩阵 $x=\begin{pmatrix}0&3\\0&0\end{pmatrix}$，计算 $|x|,|x^*|$ 以及 $d_x(\varepsilon),d_{x^*}(\varepsilon)$（归一迹，$\varepsilon>0$）。非零尾部的投影是否总相同？

</div>

<div data-mb-exercise="ch128-ex05">

**练习 128.5（缩小测度区域和范数的区别）。** 在概率空间 $[0,1]$ 上取 $x_n=n^\alpha1_{[0,n^{-1}]}$，其中 $\alpha>0$。证明 $x_n\to0$ 在测度中成立，并给出对固定有限 $p\ge1$ 的 $\|x_n\|_p$ 及其趋零的充要条件。

</div>
