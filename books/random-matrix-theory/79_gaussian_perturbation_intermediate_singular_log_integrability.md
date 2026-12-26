# 第七十九章　控制零附近的不只一个奇异值：对数行列式的可积性

若想由奇异值经验分布读出非正规矩阵的对数行列式，只知道最小奇异值很少特别小还不够。许多略小的奇异值即使不达到最小值尺度，也可能带来大量负对数。为此本章先删掉若干行，使剩余矩阵的行与其余各行张成空间之间有更高的余维，投影距离的逆平方便有有限期望。结合主子矩阵交错，可以将这个矩形估计转移为整簇小奇异值的统一计数及对数可积性。

## 79.1　行距离的负二阶矩

设 $C=D+\sigma G_{m,n}$，$1\le m<n$，$D$ 为确定 $m\times n$ 复矩阵，$G_{m,n}$ 为独立标准复高斯条目的矩阵。将第 $i$ 行看作复欧氏空间中的行向量；令 $d_i$ 为该行到其余 $m-1$ 行复线性张成空间的距离。全维密度使各行线性无关几乎必然。

**引理 79.1（逆平方奇异值与行距离）。** 若 $s_1(C),\ldots,s_m(C)>0$ 为全部 $m$ 个正奇异值，则
$$
\sum_{j=1}^m s_j(C)^{-2}=\sum_{i=1}^m d_i^{-2}.
\tag{79.1}
$$

**证明。** $CC^*$ 为正定 Gram 阵，其特征值为 $s_j(C)^2$，故逆的迹为左式。将第 $i$ 行及对应列移动到第一位，分块后的下右块是其余行的正定 Gram 阵；若 $m=1$，此块为空。第一对角的 Schur 补正是该行的范数平方减去它在其余行张成空间上正交投影的范数平方，即 $d_i^2$。具体地，投影的系数通过其余行的 Gram 阵求逆得到，故这一下式与 Schur 补相同。分块逆的首对角元素等于 Schur 补的倒数，因而 $(CC^*)^{-1}_{ii}=d_i^{-2}$。对 $i$ 求和得结论。证毕。

**引理 79.2（余维至少二时的距离估计）。** 对任意确定 $D$，
$$
\mathbb E d_i^{-2}\le\frac1{\sigma^2(n-m)},\qquad
\mathbb E\sum_{j=1}^m s_j(C)^{-2}\le\frac{m}{\sigma^2(n-m)}.
\tag{79.2}
$$

**证明。** 条件于其余 $m-1$ 行，其正交补维数为 $q=n-m+1\ge2$；在该补空间的正交坐标中，待考察行的投影分布为 $\mu+\sigma g$，其中 $\mu\in\mathbb C^q$ 为给定均值，$g$ 具有独立标准复高斯坐标。于是 $d_i^2=\|\mu+\sigma g\|^2$ 依条件分布。对 $t\ge0$，在每个复坐标的高斯积分中配方，得到
$$
\mathbb E[e^{-t\|\mu+\sigma g\|^2}]
=(1+\sigma^2t)^{-q}\exp\left(-\frac{t\|\mu\|^2}{1+\sigma^2t}\right)
\le(1+\sigma^2t)^{-q}.
$$
由 $x^{-1}=\int_0^\infty e^{-tx}\,dt$ 对 $x>0$，应用 Tonelli，
$$
\mathbb E[d_i^{-2}\mid\text{其余行}]\le\int_0^\infty (1+\sigma^2t)^{-q}dt
=\frac1{\sigma^2(q-1)}.
$$
再取期望与引理 79.1 相加即得两式。证毕。

当 $m=n$ 时 $q=1$，最后积分发散；因此为获得有限逆平方距离矩，删行而增加余维是必要的步骤，不能不加检查地复用满方阵结果。

## 79.2　删行交错给中间小奇异值估计

令 $B=M+\sigma G_{n,n}$，将奇异值按非减顺序写成 $0<s_{(1)}\le\cdots\le s_{(n)}$。

**定理 79.3（第 $k$ 小奇异值的概率界）。** 对所有 $1\le k\le n$、$t>0$，有统一估计
$$
\Pr(s_{(k)}(B)\le t)\le\min\left(1,\frac{6nt^2}{\sigma^2 k^2}\right).
\tag{79.3}
$$

**证明。** $k=1$ 由定理 78.2 成立。令 $k\ge2$，取 $r=\lfloor k/2\rfloor\ge1$，从 $B$ 删除固定的 $r$ 行，得矩形 $C$，其行数 $m=n-r<n$。矩阵 $CC^*$ 是 $BB^*$ 的主子矩阵。若其奇异值按非减顺序为 $\tilde{s}_1,\ldots,\tilde{s}_m$，由 Courant–Fischer 交错不等式，
$$
s_{(j)}^2\le\tilde{s}_j^2\le s_{(j+r)}^2,\qquad 1\le j\le m.
$$
若 $s_{(k)}\le t$，则 $\tilde{s}_j\le t$ 对所有 $1\le j\le k-r$ 成立，故 $\sum_j\tilde{s}_j^{-2}\ge(k-r)/t^2$。应用 Markov 不等式及 (79.2) 得
$$
\Pr(s_{(k)}\le t)\le\frac{(n-r)t^2}{\sigma^2r(k-r)}
\le\frac{nt^2}{\sigma^2r(k-r)}.
$$
对于 $k\ge2$，有 $r(k-r)\ge k^2/6$：偶数时为 $k^2/4$，奇数时为 $(k^2-1)/4\ge k^2/6$。与概率上界一合并得 (79.3)。证毕。

关键在于删掉约 $k/2$ 行后，原方阵里出现 $k$ 个小奇异值会迫使矩形阵仍有约 $k/2$ 个小奇异值，同时余维又增加到约 $k/2$；两个因子共同带来分母 $k^2$。

## 79.3　归一化高斯扰动的零端平均计数

现在固定 $\sigma=1/\sqrt n$，$M=M_n$ 仍可为任意确定方阵。令 $\mu_n=n^{-1}\sum_i\delta_{s_{(i)}(B)}$ 为奇异值经验测度，$F_n(t)=\mathbb E\mu_n([0,t])$。

**推论 79.4（统一期待计数界）。** 对所有 $t>0$，
$$
F_n(t)\le\min(1,3\sqrt6\,t).
\tag{79.4}
$$

**证明。** 依 (79.3) 与指标函数求和，$n F_n(t)\le\sum_{k=1}^n\min(1,(a/k)^2)$，其中 $a=\sqrt6\,nt$。可将求和延伸到全体正整数。若 $a<1$，总和不超过 $a^2\sum_{k\ge1}k^{-2}\le2a^2\le2a$（对 $k\ge2$ 以 $\int_1^\infty x^{-2}dx$ 控制）。若 $a\ge1$，记 $K=\lfloor a\rfloor\ge a/2$，前 $K$ 项不超过 $K$，其余和不超过 $a^2\int_K^\infty x^{-2}dx=a^2/K\le2a$。合计至多 $3a$，除以 $n$ 并与一比较即可。证毕。

**推论 79.5（零端对数可积性）。** 对 $0<\varepsilon<1$，
$$
\mathbb E\int_{(0,\varepsilon]}|\log s|\,d\mu_n(s)
\le 3\sqrt6\,\varepsilon(1+|\log\varepsilon|).
\tag{79.5}
$$

**证明。** 对每个正奇异值 $s$，
$$
|\log s|\mathbf1_{\{s\le\varepsilon\}}
=|\log\varepsilon|\mathbf1_{\{s\le\varepsilon\}}
+\int_0^\varepsilon\mathbf1_{\{s\le t\}}\frac{dt}{t}.
$$
积分求平均并用 Tonelli，然后利用 (79.4)，得右端为至多 $3\sqrt6\,\varepsilon|\log\varepsilon|+3\sqrt6\,\varepsilon$。证毕。

## 79.4　对数行列式的收敛判据

**命题 79.6（由奇异值弱收敛到对数行列式）。** 假定 $\sup_n n^{-1}\|M_n\|_F^2<\infty$，且上述奇异值测度 $\mu_n$ 依概率弱收敛到某个确定概率测度 $\mu$ 于 $[0,\infty)$。则 $\int|\log s|\,d\mu(s)<\infty$，特别是 $\mu(\{0\})=0$，并有
$$
\frac1n\log|\det B|=\int\log s\,d\mu_n(s)
\ \longrightarrow\ \int\log s\,d\mu(s)
\quad\text{在 }L^1\text{ 中}.
\tag{79.6}
$$

**证明。** 先注意
$$
\mathbb E\int s^2d\mu_n(s)=n^{-1}\|M_n\|_F^2+1\le C
$$
对某个有限常数 $C$ 成立：奇异值平方和为 Frobenius 范数平方，随机交叉项均值零。对 $R\ge1$，$s>R$ 时 $\log s\le s\le s^2/R$，所以正对数尾的期望至多 $C/R$。负对数尾由 (79.5) 一致控制。此外对 $\varepsilon=1/2$、$R=2$ 的中间区域，对数绝对值有界，故 $\mathbb E\int|\log s|d\mu_n$ 一致有界。

将正负对数部分分别在高度 $K$ 截断（零处的负部分截断取 $K$），所得函数有界连续；弱收敛依概率推出这些积分的期望收敛，因为它们一致有界。对 $K$ 取极限并用单调收敛，便得极限测度上的全部绝对对数可积性，且无零原子。对于 $0<\varepsilon<1<R$，取连续有界截断 $\ell_{\varepsilon,R}(s)=\log(\max(\varepsilon,\min(s,R)))$；其积分依概率收敛且有界，因此在 $L^1$ 收敛。原对数积分与截断积分之差的 $L^1$ 范数由上述两端统一尾界控制，随 $\varepsilon\downarrow0,R\uparrow\infty$ 消失；极限测度上的截断误差也由绝对可积性消失。用三角不等式完成 $L^1$ 收敛。第一等式来自 $|\det B|=\prod_i s_{(i)}(B)$。证毕。

例如在非正规谱问题中，对 $z\in\mathbb C$ 固定可取 $M_n=D_n-zI$。若能证明移位矩阵的奇异值分布弱收敛，命题 79.6 就补足了利用 $\log|\det(D_n+G/\sqrt n-zI)|$ 读取谱对数势时所需的零端积分条件。这里未证明移位奇异值分布本身收敛，也未主张只验证某个 $z$ 的对数势便得到整张复平面谱律。

## 习题

[查看本章题解](SOLUTIONS.md#第七十九章)

<div data-mb-exercise="ch79-ex01">

**习题 79.1。** 取 $m=1<n$，$C=\sigma G_{1,n}$。直接计算 $\mathbb E s_1(C)^{-2}$，核对 (79.2) 在此时恰为等式。

</div>

<div data-mb-exercise="ch79-ex02">

**习题 79.2。** 令 $n=10,k=5$。在定理 79.3 的删行方法中选择 $r=2$，写出具体概率上界，与常数六的统一表达比较。

</div>

<div data-mb-exercise="ch79-ex03">

**习题 79.3。** 在 $\sigma=1/\sqrt n$ 的尺度下，给出经验测度中奇异值不超过 $1/n$ 的数量的统一期望上界，再求数量超过 $K>0$ 的概率上界。

</div>

<div data-mb-exercise="ch79-ex04">

**习题 79.4。** 用 (79.4) 和类似 (79.5) 的积分法，证明 $0<p<1$ 时
$\mathbb E\int_{(0,\varepsilon]}s^{-p}\,d\mu_n(s)\le 3\sqrt6\,\varepsilon^{1-p}/(1-p)$。
指出为何该推导不适用于 $p\ge1$。

</div>

<div data-mb-exercise="ch79-ex05">

**习题 79.5。** 构造确定性的概率测度序列，每个测度支撑在 $(0,1]$，弱收敛到 $\delta_1$ 但对数积分不趋于零。解释此例为什么不违反命题 79.6 的结论。

</div>
