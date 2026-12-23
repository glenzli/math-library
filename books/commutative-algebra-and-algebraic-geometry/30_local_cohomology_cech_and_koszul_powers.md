# 第三十章　在原点有支撑：从幂次 Koszul 复形到增广 Čech 复形

把仿射空间的原点拿掉，某些局部截面可以粘合，却无法由原来的模延伸；某些原来的元素又会限制成零。局部上同调把这两种失败放在低次数，并继续记录高阶粘合。它由“被原点理想的某次幂杀掉”的函子导出，但真正计算时只需逐个允许若干坐标作分母。本章用幂次 Koszul 复形的直极限解释这条等价路线，特别区分增广复形和直接计算去心空间的 Čech 复形。

## 30.1　先取幂次，再取直极限

令 $S=k[x_1,\ldots,x_d]$，$d\ge1$，各变量次数为一，$\mathfrak m=(x_1,\ldots,x_d)$。对 $S$ 模 $M$，定义
$$
\Gamma_{\mathfrak m}(M)=
\{v\in M:\mathfrak m^r v=0\text{ 对某个 }r\ge1\},
\qquad H^i_{\mathfrak m}(M)=R^i\Gamma_{\mathfrak m}(M).
$$
这里先在普通模范畴定义；若 $M$ 有分次，下面的复形和全部映射也保留相应的分次。设 $I_q=(x_1^q,\ldots,x_d^q)$。有
$$
\mathfrak m^{d(q-1)+1}\subset I_q\subset\mathfrak m^q .
$$
第一项包含关系是因为总次数为 $d(q-1)+1$ 的单项式至少有一个变量指数达到 $q$。所以被某个 $I_q$ 杀掉与被 $\mathfrak m$ 的某次幂杀掉是同一条件。将模同态 $S/I_q\to M$ 取在 $\overline 1$ 上，给出
$$
H^i_{\mathfrak m}(M)\cong
\varinjlim_q\operatorname{Ext}_S^i(S/I_q,M).
\tag{30.1}
$$
为证明它，先在零次用刚才的元素描述得到等式，然后对 $M$ 的注入分解逐项使用它。滤过直极限在模中正合：关系是否成立、有限个元素是否可同时提升，可分别在各自的层验证，再移到共同的充分高层。因此直极限可与取上同调交换，给出 (30.1)。转移映射来自满射 $S/I_{q+1}\to S/I_q$，由于 Ext 对第一变量反变，方向是从 $q$ 到 $q+1$。

**定理 30.1。** 对 $J\subseteq\{1,\ldots,d\}$ 记 $x_J=\prod_{j\in J}x_j$，空积为一。局部上同调由下列增广 Čech 复形计算：
$$
C^p_{\mathfrak m}(M)=\bigoplus_{|J|=p}M_{x_J},
\qquad
d|_J=\sum_{i\notin J}(-1)^{\#\{j\in J:j<i\}}\operatorname{loc}_{J,J\cup\{i\}} .
\tag{30.2}
$$
特别是 $C^0_{\mathfrak m}(M)=M$，而不是单坐标已局部化的直和；$\operatorname{loc}$ 表示进一步允许 $x_i$ 作分母。

**证明。** $x_1^q,\ldots,x_d^q$ 是正则序列：模掉较早的变量幂后，仍可把当前变量视作系数环上的多项式变量，乘它的幂只是平移系数位置，没有非零核。相应 Koszul 复形 $K(q)$ 解消 $S/I_q$。例如逐次加入一个变量时，新的复形是旧复形上乘该变量幂的映射锥；旧复形只有零次同调，而乘法在其零次同调上单射，因此新的同调仍只在零次，并取对应的商。

在 $K(q)$ 用按递增次序排列的外积基 $e_J$，边界删除 $i\in J$ 时乘 $x_i^q$ 并取交替符号。把 $K(q+1)$ 的 $e_J$ 送到 $x_J e_J$，得到提升上述满射的链映射：删除 $i$ 后一边含 $x_Jx_i^q$，另一边含 $x_{J\setminus\{i\}}x_i^{q+1}$，二者相同。施加 $\operatorname{Hom}_S(-,M)$ 后，$J$ 分量的转移映射就是乘 $x_J$。在第 $q$ 层把元素 $v$ 对应为 $v/x_J^q$，便将该直极限分量识别为 $M_{x_J}$：每个分母幂都能表示，等式判据恰是多乘某个 $x_J$ 的幂。原上链微分从 $J$ 到 $J\cup\{i\}$ 时乘 $x_i^q$，故经过识别后是
$$
\frac{x_i^q v}{x_{J\cup\{i\}}^q}=\frac{v}{x_J^q}
$$
在新局部化中的像，保留相同交替符号。若 $M$ 有分次，Koszul 的 $e_J$ 在内次数 $q|J|$，所以对应分式的次数恰为 $\deg v-q|J|$。最后用 (30.1) 得结论。$\square$

[Stacks Project 的局部上同调 §47.9](https://stacks.math.columbia.edu/tag/0952) 给出更一般的导出构造。这里的直接证明利用了**各坐标的幂构成正则序列**，不把普通 Koszul 复形对任意生成元一律当成商模的解消。

## 30.2　哪些 Laurent 单项式在顶次留下来

对 $M=S$，按多重次数把 (30.2) 分解。固定 $\mathbf b=(b_1,\ldots,b_d)\in\mathbb Z^d$，设 $N=\{i:b_i<0\}$。单项式 $x_1^{b_1}\cdots x_d^{b_d}$ 恰在 $J\supseteq N$ 的分量中出现，每份系数都是一维，非零微分只带交替符号。

若 $h\notin N$，所有可用集合中，加入或删去 $h$ 都不影响是否包含 $N$。对含 $h$ 的基元 $e_J$ 定义一个降次数映射，把它以符号 $(-1)^{\#\{j\in J:j<h\}}$ 送到 $e_{J\setminus\{h\}}$；若不含 $h$ 则送零。它与微分的反交换和为恒等：加入再删去 $h$ 的那条路径给恒等，其他索引对应两条次序相反的路径，符号抵消。这使该多重次数的复形缩约为零。若 $N$ 是全体索引，则仅在 $J=\{1,\ldots,d\}$ 有一份 $k$，它留在第 $d$ 次。于是
$$
H^i_{\mathfrak m}(S)=0\ (i\ne d),\qquad
E:=H^d_{\mathfrak m}(S)=
\bigoplus_{a_1,\ldots,a_d\ge1} k\,x_1^{-a_1}\cdots x_d^{-a_d}.
\tag{30.3}
$$
在这个表示中，乘 $x_i$ 会把相应指数加一；如果变成零，所得项已经来自未倒置 $x_i$ 的分量，在上同调中为零。因此 $E$ 不是全 Laurent 环：可见的是全负正交区，跨过边界的单项式被杀掉。

例如 $S=k[x,y]$ 时，顶次是 $S_{xy}/(S_x+S_y)$，其中 $S_x,S_y$ 通过各自的局部化映射进入 $S_{xy}$。$x^{-2}y^{-1}$ 留下非零类，而 $x^{-2}y^4$ 已来自 $S_x$，所以为零。第二十三章的射影计算也沿单项式分解；这里新增的零次 $S$ 使全非负多重次数的复形也可缩约。

## 30.3　与去心空间和射影扭层的次数怎样错一格

令 $U=\operatorname{Spec}S\setminus\{\mathfrak m\}$。用 $D(x_i)$ 覆盖，所有非空有限交都是仿射，故拟凝聚层 $\widetilde M|_U$ 的上同调由这张覆盖的**不增广** Čech 复形计算：它的零次为 $\bigoplus_i M_{x_i}$。与 (30.2) 比较得到
$$
0\to H^0_{\mathfrak m}(M)\to M\to H^0(U,\widetilde M)
 \to H^1_{\mathfrak m}(M)\to0,\qquad
H^j(U,\widetilde M)\cong H^{j+1}_{\mathfrak m}(M)\quad(j\ge1).
\tag{30.4}
$$
低次正合列的第一个局部上同调记录限制后消失的元素，第二个记录局部能粘合却不能全局延伸的截面。对 $S$ 自身且 $d\ge2$，两者都为零，故去心仿射空间的正则函数全都唯一延伸为多项式。$d=1$ 时并非如此：$H^1_{\mathfrak m}(S)=k[x,x^{-1}]/k[x]$ 正好记录极点部分。

对分次模 $M$，改用 $\mathbb P^{d-1}=\operatorname{Proj}S$ 上的标准覆盖，第 $t$ 次齐次分量 $(M_{x_J})_t$ 是相应交集上扭层 $\widetilde M(t)$ 的截面，沿用第二十二章的约定。对 (30.2) 每项取内次数 $t$，同样得到
$$
\begin{gathered}
0\to H^0_{\mathfrak m}(M)_t\to M_t\to
H^0(\mathbb P^{d-1},\widetilde M(t))\to H^1_{\mathfrak m}(M)_t\to0,\\
H^j(\mathbb P^{d-1},\widetilde M(t))\cong H^{j+1}_{\mathfrak m}(M)_t
\qquad(j\ge1).
\end{gathered}
\tag{30.5}
$$
这里 $j$ 是上同调次数，$t$ 是齐次次数，不能互换。在去心仿射公式中保留所有齐次分量，在射影公式中则固定一个齐次分量；两个空间没有被当成同一个空间。

## 习题

[查看本章题解](SOLUTIONS.md#第三十章)

<div data-mb-exercise="ch30-ex01">

**练习 30.1。** 对 $S=k[x,y,z]$，在多重次数 $(-2,0,-1)$ 写出增广 Čech 的非零部分及微分符号。把中间的指数 $0$ 改成 $-1$ 后，剩下什么？

</div>

<div data-mb-exercise="ch30-ex02">

**练习 30.2。** 对 $k[x,y]$ 的 $I_q=(x^q,y^q)$，将 $\operatorname{Ext}^2_S(S/I_q,S)$ 用 Koszul 计算，并明确它到 $H^2_{\mathfrak m}(S)$ 的映射（先忽略分次）。在 $q=3$ 时辨认 $x^2y$ 与 $x^3$ 的像。

</div>

<div data-mb-exercise="ch30-ex03">

**练习 30.3。** 对 $M=k[x,y]/(x^2)$，直接写出增广 Čech 复形，求各次局部上同调，并列出非零群的 Laurent 型基。

</div>

<div data-mb-exercise="ch30-ex04">

**练习 30.4。** 对 $S=k[x,y]$ 的模 $M=(x,y)$，用 $0\to M\to S\to k\to0$ 求 $H^i_{\mathfrak m}(M)$，并说明第一个非零群怎样反映去心平面上的截面延伸失败。

</div>

<div data-mb-exercise="ch30-ex05">

**练习 30.5。** 对 $S=k[x,y,z]$ 的去心仿射空间，求结构层的 $H^1,H^2$。再用同一个局部上同调读出 $H^2(\mathbb P^2,\mathcal O(-4))$ 的维数，并列一组 Laurent 基。

</div>
