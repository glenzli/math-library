# 第八章　重心上的 Jensen 不等式与逐点平均

前一章用全部样本同时最小化平方距离。若观测陆续到来，能不能只保存一个点，来一个样本就朝它走一小步？在欧氏空间，这样算出的点就是样本平均值；在有分岔的空间，两种平均甚至会给出不同位置。本章先把凸函数的 Jensen 不等式写成一个闭凸集的重心性质，再证明递推平均即使不等于样本重心，也会收敛到总体重心，并且有显式的平方误差界。

全章沿用第七章的空间、重心和比例插值记号。概率部分用到独立性、条件期望与 Borel–Cantelli 引理。

## 8.1 用上图像把凸不等式变成凸集结论

实值函数 $f:X\to\mathbb R$ 称为**测地凸函数**，若
$$
f([x,y]_t)\le (1-t)f(x)+tf(y),\qquad
x,y\in X,\quad 0\le t\le1.
$$
要把只涉及两个点的不等式推广到整个概率分布，可以在 $X$ 上多加一个实数坐标。

**引理 8.1（平方和积空间）。** 给 $X\times\mathbb R$ 赋距离
$$
D((x,h),(y,k))=\bigl(d(x,y)^2+|h-k|^2\bigr)^{1/2}.
$$
这个空间仍完备、可分且 CAT(0)，比例线段逐坐标插值。若 $\lambda\in\mathcal P_2(X\times\mathbb R)$ 的两个边缘分别是 $\mu$ 和 $\rho$，则
$$
b_\lambda=\left(b_\mu,\int_{\mathbb R} h\,\mathrm d\rho(h)\right).
\tag{8.1}
$$

**证明。** $D$ 的三角不等式来自两坐标各自的三角不等式和欧氏二范数的三角不等式。Cauchy 列逐坐标收敛，可数稠密集的乘积也是可数稠密集。逐坐标走比例线段时，两时刻的平方距离等于二者参数差的平方乘两个端点的平方距离，因此它们给出积空间的比例线段。将两个坐标的式 (5.4) 相加，得到积空间的中点估计；此估计针对该线段的中点。任意另一中点到它的距离由同一个估计至多为零，故定理 5.2 适用。两个边缘有有限二阶矩，而积空间的能量在 $(u,a)$ 处恰为 $F_\mu(u)+\int |a-h|^2\,\mathrm d\rho(h)$。第一项在 $b_\mu$ 处最小，第二项通过展开平方在实数均值处最小，所得两者的组合就是重心。

**定理 8.2（测地凸函数的 Jensen 不等式）。** 若 $f:X\to\mathbb R$ 下半连续且测地凸，$\mu\in\mathcal P_2(X)$ 且 $\int |f|\,\mathrm d\mu<\infty$，则
$$
f(b_\mu)\le\int_X f\,\mathrm d\mu.
\tag{8.2}
$$

**证明。** 先设 $f\in L^2(\mu)$。集合
$$
E_f=\{(x,h)\in X\times\mathbb R:h\ge f(x)\}
$$
因下半连续而闭，因测地凸性和逐坐标插值而测地凸。由可测映射 $x\mapsto(x,f(x))$ 推出的概率测度集中于 $E_f$，且在积空间有二阶矩。用推论 7.2 和式 (8.1)，其重心 $(b_\mu,\int f\,\mathrm d\mu)$ 在 $E_f$，这就是结论。

对一般可积的 $f$，固定 $o\in X$，令 $A_N=\{x:d(o,x)\le N,\ |f(x)|\le N\}$，$p_N=\mu(A_N)\uparrow1$。对足够大的 $N$，$p_N>0$，设 $\mu_N=p_N^{-1}\mu|_{A_N}$。在 $\mu_N$ 上可应用上一步，并由支配收敛知 $\int f\,\mathrm d\mu_N\to\int f\,\mathrm d\mu$。还需验证重心收敛。造一个以 $\mu,\mu_N$ 为边缘的耦合：在 $A_N$ 上原样保留质量，将其余质量按乘积测度 $\mu|_{X\setminus A_N}\otimes\mu_N$ 搬运。其一阶运输代价至多是
$$
\int_{X\setminus A_N} d(o,x)\,\mathrm d\mu(x)
 +(1-p_N)\int_X d(o,y)\,\mathrm d\mu_N(y).
$$
第一项趋零，因为 $d(o,\cdot)$ 可积；第二个积分不超过 $p_N^{-1}\int d(o,y)\,\mathrm d\mu(y)$，所以第二项也趋零。定理 7.5 给出 $b_{\mu_N}\to b_\mu$。最后用下半连续性，
$$
f(b_\mu)\le\liminf_{N\to\infty} f(b_{\mu_N})
 \le\lim_{N\to\infty}\int f\,\mathrm d\mu_N=\int f\,\mathrm d\mu.
$$

**例题 8.3（平均距离与平均平方距离不同）。** 令三臂星形树的每条臂在单位半径处各放质量 $1/3$，取其中一个端点 $a$。比较重心处的距离和平均距离。

**解。** 由式 (7.5)，$b_\mu=o$，由不同臂间距为 $2$，
$$
d(a,b_\mu)=1<\int d(a,x)\,\mathrm d\mu(x)=4/3.
$$
左侧是重心的距离，右侧是距离的均值；两者不能互换。点距离沿测地线凸：由式 (5.4) 与 $d(x,y)\ge|d(a,x)-d(a,y)|$，得到 $d(a,[x,y]_t)\le(1-t)d(a,x)+t d(a,y)$。故上面的计算也给出式 (8.2) 的严格不等式实例。

## 8.2 一次只看一个样本

对独立同分布的 $X$ 值随机变量 $Z_1,Z_2,\ldots$，公共分布为 $\mu\in\mathcal P_2(X)$，递推定义**逐点均值**
$$
S_1=Z_1,\qquad S_n=[S_{n-1},Z_n]_{1/n}\quad(n\ge2).
\tag{8.3}
$$
该定义不依赖于嵌入线性空间。为说明其可测性，先由共起点的两个边上点的 CAT(0) 比较，
$d([a,x]_t,[a,y]_t)\le t\,d(x,y)$：在欧氏比较三角形里，两个同参数点的距离恰为 $t\,d(x,y)$。把方向倒过来也有共终点估计；在 $[x,y]_t$ 和 $[x',y']_t$ 之间插入 $[x',y]_t$，得
$$
d([x,y]_t,[x',y']_t)
 \le (1-t)d(x,x')+t\,d(y,y').
\tag{8.4}
$$
所以固定 $t$ 的插值对两个端点联合连续，逐点均值是 Borel 可测的随机变量。式 (8.4) 也给出到固定点距离的凸性，只需取 $x'=y'$ 为该点。

**定理 8.4（均方收敛与几乎处处收敛）。** 设 $b=b_\mu$，$\sigma^2=F_\mu(b)$。则
$$
\mathbb E\,d(S_n,b)^2\le\frac{\sigma^2}{n}
\quad(n\ge1),\qquad
d(S_n,b)\longrightarrow0\quad\text{几乎处处}.
\tag{8.5}
$$

**证明。** 由式 (8.4) 和实数平方凸性，对固定 $n$ 可递推得 $d(S_n,b)^2$ 可积；$d(S_{n-1},Z_n)^2$ 也可积。记 $\mathcal F_{n-1}$ 为前 $n-1$ 次观测生成的信息，取 $t=1/n$。将式 (5.4) 应于从 $S_{n-1}$ 到 $Z_n$ 的线段与第三点 $b$，再对 $\mathcal F_{n-1}$ 条件取期望。独立性给出 $\mathbb E(d(Z_n,b)^2\mid\mathcal F_{n-1})=\sigma^2$，以及 $\mathbb E(d(S_{n-1},Z_n)^2\mid\mathcal F_{n-1})=F_\mu(S_{n-1})$。由方差不等式 (7.2)，
$$
\begin{aligned}
\mathbb E\bigl(d(S_n,b)^2\mid\mathcal F_{n-1}\bigr)
&\le(1-t)d(S_{n-1},b)^2+t\sigma^2-t(1-t)F_\mu(S_{n-1})\\
&\le (1-t)^2d(S_{n-1},b)^2+t^2\sigma^2.
\end{aligned}
\tag{8.6}
$$
取期望再乘 $n^2$，得 $n^2\mathbb E d(S_n,b)^2\le(n-1)^2\mathbb E d(S_{n-1},b)^2+\sigma^2$。由起点 $\mathbb E d(S_1,b)^2=\sigma^2$ 即得均方界。

为推出几乎处处收敛，先用 Markov 不等式和 $\sum_{k\ge1}k^{-2}<\infty$，在 $n=k^2$ 上应用 Borel–Cantelli（对误差阈值 $1,1/2,1/3,\ldots$ 分别应用），得到 $d(S_{k^2},b)\to0$ 几乎处处。接下来用式 (8.4) 在每一步的距离凸性：当 $k^2\le n<(k+1)^2$，
$$
n\,d(S_n,b)\le
 k^2d(S_{k^2},b)+\sum_{j=k^2+1}^{(k+1)^2}d(Z_j,b).
$$
设尾块归一化和为 $A_k=k^{-2}\sum_{j=k^2+1}^{(k+1)^2}d(Z_j,b)$。它的均值为 $(2k+1)k^{-2}\mathbb E d(Z_1,b)\to0$。由独立性，其方差为 $(2k+1)k^{-4}\operatorname{Var}(d(Z_1,b))$，对 $k$ 可求和。对 $A_k-\mathbb E A_k$ 用 Chebyshev 和 Borel–Cantelli，得 $A_k\to0$ 几乎处处。用 $n\ge k^2$ 除上式，得到全序列收敛。仅对每个 $n$ 直接求和 Markov 界会遇到 $\sum_n1/n$ 发散，因此这里要另外控制两平方数之间的整段误差。

**例题 8.5（递推均值不是经验重心）。** 三臂星形树的三个单元端点记为 $a_1,a_2,a_3$。按 $a_1,a_2,a_3$ 的顺序，$S_2=o$，$S_3$ 在第三臂的 $1/3$ 处。由式 (7.5)，均匀经验分布的重心却是原点。之所以能同时有这个反例和定理 8.4，是因为前者谈一个固定有限输入；后者用新的独立总体观测平均掉误差，并不声称两种算法逐次相同。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 对任意非空闭测地凸集 $C\subset X$，证明 $x\mapsto d(x,C)$ 是测地凸函数，并写出它在重心处的 Jensen 界。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 把引理 8.1 的第二个因子换成任意非空完备可分 CAT(0) 空间 $Y$，证明平方和距离下仍是 CAT(0)，并由两个边缘分别计算任意联合概率测度的重心。需要独立性吗？

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 设 $X$ 为可分实 Hilbert 空间，公共分布仅有有限多个原子。直接用向量内积证明逐点均值是样本算术平均，且 $\mathbb E\|S_n-b\|^2=\sigma^2/n$。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 给定整数 $m\ge1$ 和初值 $z\in X$，令 $T_0=z$、$T_n=[T_{n-1},Z_n]_{1/(m+n)}$。证明
$$
\mathbb E\,d(T_n,b)^2
 \le \frac{m^2d(z,b)^2+n\sigma^2}{(m+n)^2}.
$$
并举出等号成立的情形。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 对例题 8.5 的三个单位端点，只改变它们的输入次序。求可以出现的所有 $S_3$ 以及其到经验重心的距离；用能量直接求每个 $S_3$ 比经验重心多出的平方距离代价。

</div>
