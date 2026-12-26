# 第三十七章　多变量盒域的 Bernstein 系数：用有限总体碰撞控制升阶误差

第三十五章证明了区间内严格正的一元多项式经过足够升阶后必有严格正的 Bernstein 系数。本章把这一路线推广到单位盒 $[0,1]^d$：每个变量使用自己的次数，形成张量积 Bernstein 基。我们还给出一个直接的系数误差证明，把幂基的 Bernstein 系数与网格值分别看作无放回、有放回抽取的概率，从而得到易于解释的显式上界。

## 37.1　盒域上的张量积基与凸围栏

对整数 $n\ge0$，一维 Bernstein 多项式记为
$$
 b_{n,i}(s)=\binom ni s^i(1-s)^{n-i},\quad 0\le i\le n .
$$
设 $N=(N_1,\dots,N_d)$、$N_j\ge1$，$\boldsymbol i=(i_1,\dots,i_d)$ 满足 $0\le i_j\le N_j$。定义
$$
 B_{N,\boldsymbol i}(x)=\prod_{j=1}^d b_{N_j,i_j}(x_j),
             \qquad x\in[0,1]^d .
$$
由于每一维基函数非负且总和一，张量积有同样性质：$\sum_{\boldsymbol i}B_{N,\boldsymbol i}(x)=1$。同时它们构成每个变量次数不超过 $N_j$ 的多项式空间的一组基：一维 Bernstein 基为该次数空间的一组基，逐变量作唯一展开即可得到张量积唯一表示。若
$$
 f(x)=\sum_{\boldsymbol i}c_{N,\boldsymbol i}B_{N,\boldsymbol i}(x),
 \tag{37.1}
$$
就立即有凸围栏
$$
 \min_{\boldsymbol i}c_{N,\boldsymbol i}\le f(x)
                \le\max_{\boldsymbol i}c_{N,\boldsymbol i}\quad(x\in[0,1]^d).
 \tag{37.2}
$$
该界适用于整个盒，而非仅有限网格点。

若只升高第 $j$ 个变量的次数一阶，由第三十五章的一维升阶关系，新系数在其他指标固定时是原数组相邻两个系数的凸组合。具体令 $n=N_j$，新第 $j$ 指标为 $k$，则改变后的系数为
$$
 \frac{k}{n+1}c_{(\dots,k-1,\dots)}
   +\left(1-\frac{k}{n+1}\right)c_{(\dots,k,\dots)}
 \tag{37.3}
$$
（零权的越界项略去）。因此升阶不改变 $f$，而 (37.2) 的下界不会下降、上界不会上升；依次升高若干维也有同样性质。

## 37.2　幂基到张量积系数的转换

记下降阶乘 $(a)_{\underline r}=a(a-1)\cdots(a-r+1)$，空乘积为一。若 $a$ 为非负整数且 $r>a$，该值为零。令多指标 $\alpha=(\alpha_1,\dots,\alpha_d)$ 满足 $\alpha_j\le N_j$，则
$$
 x^\alpha=\prod_jx_j^{\alpha_j}
   =\sum_{\boldsymbol i} \prod_{j=1}^d
            \frac{(i_j)_{\underline{\alpha_j}}}
                 {(N_j)_{\underline{\alpha_j}}}\,
                   B_{N,\boldsymbol i}(x).
 \tag{37.4}
$$
证明只需分维使用一元恒等式
$x^r=\sum_i (i)_{\underline r}/(n)_{\underline r}\, b_{n,i}(x)$：可由 $(i)_{\underline r}\binom ni=(n)_{\underline r}\binom{n-r}{i-r}$ 后应用二项式定理核对。在整个张量空间逐维相乘给 (37.4)。

因此对有限幂基展开的任意实多项式 $f(x)=\sum_{\alpha}a_\alpha x^\alpha$，若每个 $N_j$ 至少为对应变量的次数，则
$$
 c_{N,\boldsymbol i}=\sum_\alpha a_\alpha
       \prod_{j=1}^d\frac{(i_j)_{\underline{\alpha_j}}}
                           {(N_j)_{\underline{\alpha_j}}}.
 \tag{37.5}
$$

## 37.3　用抽样概率直接比较升阶系数与网格值

对单个比值 $(i)_{\underline r}/(n)_{\underline r}$，把 $n$ 个标号中 $i$ 个标记为一，考虑连续抽取 $r$ 个标号的事件“全部标记为一”。均匀无放回抽样给上述下降阶乘比，有放回抽样给 $(i/n)^r$。将有放回列与无放回列耦合：若有放回列没有标号碰撞，即复用该列；若出现碰撞，另取均匀互异标号列。这样两个边缘律恰为所需的抽样律，所以事件概率之差的绝对值不超过碰撞概率。对 $r$ 个抽取位置的所有两两组合应用并集上界，得到
$$
 \left|\frac{(i)_{\underline r}}{(n)_{\underline r}}
       -(i/n)^r\right|
 \le\frac{r(r-1)}{2n},\qquad 0\le i\le n,\quad 0\le r\le n.
 \tag{37.6}
$$
$r=0,1$ 时两边概率相等，不等式仍成立。

**定理 37.1（张量 Bernstein 系数的统一网格误差）。** 对 (37.5) 的任意实多项式及其合法次数向量 $N$，
$$
 \max_{\boldsymbol i}
       |c_{N,\boldsymbol i}-f(i_1/N_1,\dots,i_d/N_d)|
 \le E_N,\qquad
 E_N=\sum_\alpha |a_\alpha|\sum_{j=1}^d
             \frac{\alpha_j(\alpha_j-1)}{2N_j}.
 \tag{37.7}
$$

**证明。** 固定单项式 $\alpha$ 和指标 $\boldsymbol i$。其 Bernstein 系数是 $d$ 个下降阶乘比的乘积，网格值是相应幂值的乘积。全部因子都在 $[0,1]$ 内，因此对两个因子列表 $u_j,v_j\in[0,1]$，由依次替换各位置因子的望远镜展开，
$$
 |\prod_j u_j-\prod_j v_j|\le \sum_j|u_j-v_j|.
$$
用 (37.6) 逐维控制差值，得到每个单项式的差不超过 (37.7) 内层和。再乘 $|a_\alpha|$ 并求和，给所有网格指标统一上界。证毕。

特别地，若 $f$ 在每个变量中至多一次，即多仿射函数，所有误差项恒为零，Bernstein 系数就是对应网格点的函数值。升阶不是在修改函数，而是在通过新的系数越来越紧地接近网格值。

## 37.4　严格正性与定量围栏预算

**定理 37.2（严格正多项式的有限升阶证书）。** 若
$f(x)>0$ 对整个闭盒 $[0,1]^d$ 成立，则存在一个合法次数向量 $N$ 使 (37.1) 的全部系数严格正。更具体地，记 $\delta=\min_{[0,1]^d}f>0$，只需取满足 $E_N<\delta$ 的次数向量。

**证明。** 连续多项式在紧盒上达到正的最小值。任何网格点函数值至少 $\delta$，由 (37.7) 知 $c_{N,\boldsymbol i}\ge\delta-E_N>0$。各变量同时升阶使固定多项式对应的 $E_N\to0$，因此存在这样的有限 $N$。证毕。

实际上可把系数围栏与精确极值再比较一次。取 $L_N=\min c_{N,\boldsymbol i}$、$U_N=\max c_{N,\boldsymbol i}$，由 (37.2) 和 (37.7)，
$$
 \min f-E_N\le L_N\le\min f,\qquad
 \max f\le U_N\le\max f+E_N .
 \tag{37.8}
$$
所以围栏不仅能证明严格正性，亦以显式误差逼近整个盒上的真实极值。这与仅在有限均匀网格上取最小值、最大值不同：系数围栏自动控制网格之间的全部点。

如果 $f\ge0$ 但在盒内部某点 $x_*$ 取零，并非恒零，则不可能找到全部非负 Bernstein 系数。原因是当每个 $x_{*,j}\in(0,1)$ 时，每个 $B_{N,\boldsymbol i}(x_*)$ 严格正；若系数全部非负，其加权和为零只能使每个系数为零，矛盾。对于只在边界有零点的多项式，部分基函数会在边界消失，故该论证不能排除非负系数证书。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 对 $f(x,y)=1+2x-3y+4xy$，求任意 $N_1,N_2\ge1$ 时的 Bernstein 系数，并说明 (37.7) 的误差界为何恰为零。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 对 $f(x,y)=3+x^2y^3-2x^3$，取 $N_1=10,N_2=20$。由 (37.7) 计算系数相对于网格值的统一误差上界。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 设 $f(x,y)=(x-1/2)^2+(y-1/2)^2+1/8$，取相同偶数次数 $N_1=N_2=n\ge2$，用 (37.5) 计算最中心的系数，并求使该系数严格正的最小偶数 $n$。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 证明只升高一个变量次数时，系数的最小值不减、最大值不增，并解释为什么不需要证明极值落在某个网格点。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 证明 $f(x,y)=(x-y)^2$ 不可能具有全非负的张量 Bernstein 系数，尽管它在闭盒上非负。

</div>
