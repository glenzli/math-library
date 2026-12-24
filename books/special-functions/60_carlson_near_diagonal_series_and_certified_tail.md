# 第六十章　Carlson 近等参数展开的任意阶递推与严格尾界

先前的 Carlson 倍换算法可以使不相等的参数趋于相同，并通过直接夹逼获得余量证书。对于已经很接近的参数，我们还希望用更高阶的局部展开减少继续倍换的次数。前几章的二阶校正仅给出了渐近余项；本章引入共同的归一化积分，将它在任意阶上的系数化为递推，并由正系数主控级数给出可直接计算的严格截断尾界。

## 60.1 正指数的归一化积分

设 $r\ge1$ 为正整数，$\beta_i>0$、$x_i>0$（$1\le i\le r$），令 $B=\sum_i\beta_i>1$。定义

$$
H_{\boldsymbol\beta}(\boldsymbol x)
=(B-1)\int_0^\infty\prod_{i=1}^r(t+x_i)^{-\beta_i}\,dt.
$$

严格正参数保证零附近无奇性；无穷远处核为 $O(t^{-B})$，故积分有限。所有相量取正实数幂。若所有 $x_i=a>0$，则直接积分给出 $H_{\boldsymbol\beta}(a,\ldots,a)=a^{1-B}$。令 $t=av$ 也得到齐次性 $H_{\boldsymbol\beta}(a\boldsymbol x)=a^{1-B}H_{\boldsymbol\beta}(\boldsymbol x)$。

Carlson 第一类、第二类及第三类积分分别对应指数向量

$$
R_F: (\tfrac12,\tfrac12,\tfrac12),\qquad
R_D:(\tfrac12,\tfrac12,\tfrac32),\qquad
R_J:(\tfrac12,\tfrac12,\tfrac12,1).
$$

这三个指数和分别为 $3/2,5/2,5/2$，所以定义的归一化因子 $B-1$ 正好恢复过去的 $1/2$、$3/2$、$3/2$。当某个 Carlson 根号参数为零时，可以先作一次倍换得到严格正参数，然后使用本章级数；下面的展开本身只处理正参数。

## 60.2 近等参数的系数递推

选择一个正中心 $A$（例如加权平均 $A=\sum_i\beta_i x_i/B$），写 $x_i=A(1+\delta_i)$，并假设 $\eta=\max_i|\delta_i|<1$。先换元 $t=Av$，再令 $u=(1+v)^{-1}$，则

$$
A^{B-1}H_{\boldsymbol\beta}(\boldsymbol x)
=(B-1)\int_0^1u^{B-2}\prod_i(1+\delta_i u)^{-\beta_i}\,du.
$$

定义生成函数 $C(u)=\prod_i(1+\delta_i u)^{-\beta_i}=\sum_{m=0}^\infty c_m u^m$。在 $|u|\le1$ 内，各因子的二项级数绝对收敛，故有限乘积可展开，给出

$$
c_m=(-1)^m
\sum_{k_1+\cdots+k_r=m}
\prod_{i=1}^r \frac{(\beta_i)_{k_i}}{k_i!}\delta_i^{k_i},
$$

其中 $(b)_k=b(b+1)\cdots(b+k-1)$、$(b)_0=1$。因此

$$
|c_m|\le \frac{(B)_m}{m!}\eta^m,
$$

因为同符号主控系数是 $\prod_i(1-\eta u)^{-\beta_i}=(1-\eta u)^{-B}$ 的第 $m$ 项。由一致绝对收敛且 $u^{B-2}$ 在 $[0,1]$ 可积，可以逐项积分得到精确的级数公式

$$
H_{\boldsymbol\beta}(\boldsymbol x)
=A^{1-B}\sum_{m=0}^\infty \frac{B-1}{B-1+m}c_m.
$$

与其枚举所有多重指标，不如从对数导数得到递推。记 $p_j=\sum_i\beta_i\delta_i^j$，则在收敛圆盘内，

$$
\frac{C'(u)}{C(u)}=-\sum_i\frac{\beta_i\delta_i}{1+\delta_i u}
=\sum_{j=1}^\infty(-1)^j p_j u^{j-1}.
$$

乘以 $C$ 后比较幂级数系数，得到

$$
c_0=1,\qquad
m c_m=\sum_{j=1}^m(-1)^j p_j c_{m-j}\quad(m\ge1).
$$

计算到第 $M$ 阶只须依次计算 $p_1,\ldots,p_M$ 和上述卷积递推。若中心选为加权平均，则 $p_1=0$，于是

$$
c_1=0,\quad c_2=p_2/2,\quad c_3=-p_3/3,\quad
c_4=p_4/4+p_2^2/8.
$$

例如 $R_F$ 的 $c_2$ 项在积分后为 $\sum_i\delta_i^2/20$，$R_J$ 的该项为 $3\sum_i\beta_i\delta_i^2/14$，精确恢复前几章的二阶校正。

## 60.3 严格的截断尾量

设 $M\ge0$ 为舍入前的截断次数，$S_M=\sum_{m=0}^M (B-1)c_m/(B-1+m)$。上述系数主控给

$$
|H_{\boldsymbol\beta}(\boldsymbol x)-A^{1-B}S_M|
\le A^{1-B}\sum_{m=M+1}^\infty \frac{(B-1)_m}{m!}\eta^m,
$$

因为 $(B-1)(B)_m/(B-1+m)=(B-1)_m$ 对每个 $m\ge0$ 成立。记 $T_m=(B-1)_m\eta^m/m!$。当 $\eta=0$ 时所有高阶项均为零，余项严格为零。对 $\eta>0$，

$$
\frac{T_{m+1}}{T_m}=\eta\frac{B-1+m}{m+1}.
$$

若 $1<B\le2$，该比值不超过 $\eta$。若 $B>2$，该比值随 $m$ 单调下降，因而对 $m\ge M+1$ 不超过 $\eta(B+M)/(M+2)$。统一记

$$
q=\eta\max\left(1,\frac{B+M}{M+2}\right).
$$

对任何 $q<1$ 的截断位置，尾级数被首个舍弃项的几何级数控制，得到可直接使用的严格证书

$$
\left|H_{\boldsymbol\beta}(\boldsymbol x)-A^{1-B}S_M\right|
\le A^{1-B}\frac{(B-1)_{M+1}}{(M+1)!}
\frac{\eta^{M+1}}{1-q}.
$$

给定 $\eta<1$，总可通过足够大的 $M$ 使 $q<1$。在 Carlson 三类积分中，$B$ 不超过 $5/2$；若 $\eta\le1/2$，甚至对所有 $M\ge0$ 都有 $q\le5/8<1$。因此倍换使参数靠近后，可使用这套高阶级数和其实际尾界，不必只依赖未知的 $O(\eta^3)$。若计算使用有限精度，还必须将 $S_M,A^{1-B}$ 以及尾界的舍入误差以区间运算纳入证书。

## 60.4 一个二阶展开的实例

设 $R_F$ 的参数为 $(9/10,1,11/10)$。加权中心为一，三个相对偏差为 $-1/10,0,1/10$，$\eta=1/10$，$B=3/2$。由 $p_1=0$、$p_2=1/100$，得 $c_2=1/200$。截断 $M=2$ 时归一化和为

$$
S_2=1+\frac{1/2}{5/2}\frac1{200}=1+\frac1{1000}.
$$

首个舍弃项的主控为 $T_3=(1/2)_3(1/10)^3/3!=1/3200$，$q=1/10$，故

$$
\left|R_F(9/10,1,11/10)-\frac{1001}{1000}\right|
\le\frac1{2880}.
$$

本例中三阶真实系数因对称性恰为零，还可进一步使用更高截断位置改进界；但即使不知道这种特殊对称性，所给证书也已严格成立。

## 60.5 习题

<div data-mb-exercise="ch60-ex01">

从归一化积分依次作两次变量代换，推导 $[0,1]$ 上的表达式及齐次性，并说明三个 Carlson 积分的指数向量。

</div>

<div data-mb-exercise="ch60-ex02">

用二项级数推导 $c_m$ 的多重指标公式及 $|c_m|\le (B)_m\eta^m/m!$，说明逐项积分合法。

</div>

<div data-mb-exercise="ch60-ex03">

利用对数导数证明 $m c_m=\sum_{j=1}^m(-1)^j p_j c_{m-j}$，再在加权中心选择下求 $c_1,\ldots,c_4$。

</div>

<div data-mb-exercise="ch60-ex04">

严格推导截断尾界，包括 $T_m$ 的比值估计及当 $\eta<1$ 时为何总可选择足够高的截断次数使 $q<1$。

</div>

<div data-mb-exercise="ch60-ex05">

对 $R_D(9/10,11/10,1)$，使用加权中心计算 $B,\delta_i,p_2,c_2$，求归一化截断 $M=2$ 的近似值和严格尾界。

</div>

[本章习题解答](SOLUTIONS.md#第六十章)
