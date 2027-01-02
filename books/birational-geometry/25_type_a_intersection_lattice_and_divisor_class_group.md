# 第二十五章　A 型奇点的例外交数格、分数拉回与 Weil 除子类群

A 型奇点上经过奇点的 Weil 除子在解消上具有严格变换。来自原曲面的 Cartier 除子的总拉回与每条例外曲线的交数均为零，而严格变换未必满足这一正交条件。因此须在线性组合中加入例外除子，其系数一般为有理数。通过例外交数矩阵的逆矩阵可以确定数值拉回，并利用坐标环计算及余核同态说明它与 Weil 除子类群的关系。

## 25.1　沿例外链做带边界的差分

沿用 $X_m:xy=z^{m+1}$，设 $N=m+1$，例外曲线为 $E_1,\ldots,E_m$。定义矩阵 $C$ 为例外交数矩阵的相反矩阵，即对角为 $2$，相邻下标对应的矩阵元为 $-1$，其他为零。对向量 $t=(t_1,\ldots,t_m)$，补上 $t_0=t_N=0$，便有
$$
(Ct)_j=2t_j-t_{j-1}-t_{j+1},\qquad
t^\mathsf{T}Ct=\sum_{j=0}^{m}(t_{j+1}-t_j)^2.
$$
因此该实二次型正定，例外交数矩阵负定。取第 $a$ 个标准基向量为方程右端，其非零分量为 $1$、其余为零时，解在 $a$ 两侧都满足二阶差分为零，因此是两段线性函数；两端满足零边界条件，在分段连接点处斜率减小 $1$，得到
$$
(C^{-1})_{ja}=\frac{\min(j,a)(N-\max(j,a))}{N}.
\tag{25.1}
$$
可直接代入：左段斜率为 $(N-a)/N$，右段斜率为 $-a/N$，左、右两段斜率之差为 $1$。两端满足零边界条件，正定性保证方程解唯一。若展开三对角行列式，令 $d_m=\det C$，有 $d_0=1,d_1=2,d_m=2d_{m-1}-d_{m-2}$，故 $d_m=N$。

设非例外曲线的严格变换为 $\widetilde D$，设 $b_j=\widetilde D\cdot E_j$。若构造 $\widetilde D+\sum_j t_j E_j$ 使其与每条例外曲线的交数均为零，就必须解 $Ct=b$；式 (25.1) 给唯一有理解。这里用的是 $\widetilde D$ 与例外链的交数，但并不预设任意 Weil 除子均可作通常的 Cartier 拉回。若某个正倍数 $qD$ 是 Cartier，则其拉回除子与例外交数为零（其线丛经例外曲线到原曲面一点的常值映射拉回，故限制线丛度为零），除以 $q$ 所得必与上述解吻合。

## 25.2　两个坐标轴的分数拉回

记 $D_x=\{x=z=0\}$，即沿 $y$ 轴的曲线；记 $D_y=\{y=z=0\}$。前者的严格变换在上一章最后一图是 $r_N=0$，与 $E_m$ 横截相交一次，且与其他例外曲线不相交。后者在第一图是 $s_1=0$，横交 $E_1$ 一次。用式 (25.1) 的最后一列与第一列，得到数值拉回
$$
\widetilde D_x+\sum_{j=1}^m\frac{j}{N}E_j,\qquad
\widetilde D_y+\sum_{j=1}^m\frac{N-j}{N}E_j.
\tag{25.2}
$$
亦可直接由坐标表达式验证。沿 $D_x$ 的一般点，$y$ 可逆，$x=z^N/y$，所以 $x$ 的除子是 $N D_x$。在第 $j$ 图的 $E_j$ 一般点，$r_j$ 是参数、$s_j$ 可逆，故 $\operatorname{ord}_{E_j}(x)=j$；同理 $\operatorname{ord}_{E_j}(y)=N-j$、$\operatorname{ord}_{E_j}(z)=1$。因此第一式为 $\operatorname{div}(x\circ\pi)/N$，第二式为 $\operatorname{div}(y\circ\pi)/N$。它们之和恰是 $\operatorname{div}(z\circ\pi)$，两坐标轴的分数拉回沿各例外曲线的系数之和为一。

特别地，$D_x$ 在原点并非 Cartier。若 $qD_x$ 在原点附近为 Cartier，其拉回必须是整数除子，而式 (25.2) 中 $E_1$ 的系数为 $q/N$，所以 $q$ 必是 $N$ 的倍数。又 $ND_x$ 是主除子，最小 Cartier 指数正是 $N$。

## 25.3　直接在坐标环中计算 Weil 类群

先证明正规性。令各 $N$ 次单位根 $\zeta$ 在 $\mathbb C[u,v]$ 上按 $(u,v)\mapsto(\zeta u,\zeta^{-1}v)$ 作用。一个单项式不变，恰是两指数之差被 $N$ 整除；约去公共的 $(uv)$ 幂之后，剩下的是 $u^N$ 或 $v^N$ 的幂。故不变环由 $x=u^N,y=v^N,z=uv$ 生成，关系 $xy=z^N$ 生成全部关系：依此关系将每个单项式化为 $x^a z^b$ 或 $y^a z^b$，其中 $a=0$ 的单项式只计一次；这些约化单项式映到两两不同的 $(u,v)$ 单项式。若不变环分式域中的元素整于不变环，它也整于 $\mathbb C[u,v]$，所以落在后者；又它作为不变元的分式，仍在群作用下不变，故落回不变环。这证明 $X_m$ 正规，Weil 除子类群可用余维一阶数计算。

在 $x\ne0$ 的开集，坐标环是 $\mathbb C[x,x^{-1},z]$，为唯一分解整环。任意 Weil 除子在这个开集上因而主；减去同一有理函数在全空间的主除子，剩下的支持只在补集。这个补集只有一个素除子 $D_x$，所以类群由它生成。若有 $\operatorname{div}(f)=jD_x$，则在 $x\ne0$ 的开集内没有零极点。在这个唯一分解整环里，将 $f$ 写成既约分式，可知它为单位，故 $f=a x^k$，$a\in\mathbb C^\times$、$k\in\mathbb Z$。于是 $j=kN$。因此
$$
\operatorname{Cl}(X_m)\simeq\mathbb Z/N\mathbb Z,\qquad [D_x]\longmapsto 1.
\tag{25.3}
$$
这是仿射曲面模型的 Weil 类群计算；关于原点的 Cartier 指数已由局部拉回另行检查，故应区分全局除子类群与局部 Cartier 指数。

## 25.4　例外交数矩阵余核与 Weil 类群

把 $\mathbb Z^m/C\mathbb Z^m$ 的标准基像记为 $e_1,\ldots,e_m$，并置 $e_0=e_N=0$。第 $j$ 列关系是 $2e_j=e_{j-1}+e_{j+1}$，因此 $e_j=j e_1$，且 $Ne_1=0$。反过来 $e_j\mapsto j\bmod N$ 满足全部关系，所以该余核恰是一个 $N$ 阶循环群。

还可建立两个群之间的自然同态。任给 Weil 除子 $D$，将其严格变换与各条 $E_j$ 的交数组成整数向量。在光滑消解上，若把 $D$ 改为 $D+\operatorname{div}(f)$，严格变换的差等于 $\operatorname{div}(f\circ\pi)$ 减去其沿各 $E_j$ 的整数倍。主除子与完整例外曲线的交数为零，因例外除子系数变化所得的交数向量属于 $C\mathbb Z^m$。因此这一定义下降成同态
$$
\operatorname{Cl}(X_m)\longrightarrow\mathbb Z^m/C\mathbb Z^m.
$$
$D_x$ 的向量正是 $e_m$，而 $m=N-1$ 与 $N$ 互素，所以它生成余核，此同态即为同构。例外链上的分数解、Weil 类的阶与坐标函数的消失阶，由此通过上述同构建立联系。

A 型链与循环商的通常描述可参见 [Miles Reid, *The Du Val Singularities*](https://mreid.warwick.ac.uk/surf/more/DuVal.pdf)。本章的类群同构已通过坐标环和交叉向量直接证明，没有假定所有曲面奇点的类群都由相同方式给出。

## 习题

[查看本章题解](SOLUTIONS.md#第二十五章)

<div data-mb-exercise="ch25-ex01">

**练习 25.1。** 对 $xy=z^2$，分别用交数矩阵和 $x$ 的除子求 $D_x$ 的分数拉回，并说明它的 Cartier 指数是几。

</div>

<div data-mb-exercise="ch25-ex02">

**练习 25.2。** 对三条例外曲线的链，求满足 $Ct=(0,1,0)^\mathsf{T}$ 的解。判断余核中 $e_2$ 的阶，并与解的分母对应。

</div>

<div data-mb-exercise="ch25-ex03">

**练习 25.3。** 不解矩阵方程，只用第 $j$ 张图的坐标式算出 $x,y,z$ 在 $E_j$ 上的阶。由此算出 $\operatorname{div}(z\circ\pi)$ 在两条严格变换及例外链上的系数。

</div>

<div data-mb-exercise="ch25-ex04">

**练习 25.4。** 在 $xy=z^6$ 上判断 $4D_x-2D_y$ 是否主除子。若是，给一个有理函数实现它，并求该函数在五条例外曲线上的阶。

</div>

<div data-mb-exercise="ch25-ex05">

**练习 25.5。** 设整数 $a,b$，求 $aD_x+bD_y$ 在原点附近成为 Cartier 除子的充要条件。对于一般的 $a,b$，求使它成为 Cartier 除子的最小正倍数。

</div>
