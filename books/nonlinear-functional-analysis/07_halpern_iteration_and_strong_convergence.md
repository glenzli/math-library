# 第七章　Halpern 锚定迭代与强收敛

第五章的折叠映射把平面下半部翻到上半部。用固定比例平均后，轨道可能越过边界，停在一个并非最近的不动点。上章又说明，在无限维空间中，平均迭代一般先得到的是弱极限。如果希望迭代最终选中离指定初始参照最近的不动点，又不想提前知道不动点集合，可以在每一步加入一小份固定的参照点，而不是把这一份留给目前的位置。

## 7.1 不断减小、却又不会总量有限的权重

设 $H$ 是实 Hilbert 空间，$C\subseteq H$ 非空闭凸，$T:C\to C$ 非扩张。给定锚点 $a\in C$、初值 $x_0\in C$，选取 $0<\alpha_n<1$（$n=0,1,\ldots$），定义 Halpern 迭代为
$$
x_{n+1}=\alpha_n a+(1-\alpha_n)Tx_n .
\tag{7.1}
$$
因 $C$ 凸，每一步留在 $C$。与第 6.3 节不同，这里固定参与平均的是 $a$，而非随轨道移动的 $x_n$。让 $\alpha_n\to0$ 可以使锚点对一次更新的影响变小；若 $\sum_n\alpha_n=+\infty$，它的持续累积却仍能决定最后选中哪个解。

**引理 7.1（被逐步压低的非负误差）。** 设 $s_n\ge0$，$\alpha_n\in[0,1]$ 且 $\sum_{n\ge0}\alpha_n=+\infty$。
1. 若有 $\gamma_n\ge0$、$\sum_n\gamma_n<\infty$，使 $s_{n+1}\le(1-\alpha_n)s_n+\gamma_n$ 对所有充分大的 $n$ 成立，则 $s_n\to0$。
2. 若有实数 $\beta_n$ 使 $\limsup_n\beta_n\le0$，且 $s_{n+1}\le(1-\alpha_n)s_n+\alpha_n\beta_n$ 对所有充分大的 $n$ 成立，则 $s_n\to0$。

**证明。** 在第一种情形，从任意足够大的 $N$ 迭代不等式到 $n+1$，用各因子 $1-\alpha_j\in[0,1]$，得到
$$
s_{n+1}\le s_N\prod_{j=N}^n(1-\alpha_j)+\sum_{j=N}^n\gamma_j .
$$
乘积不超过 $\exp(-\sum_{j=N}^n\alpha_j)$，因而对固定 $N$ 随 $n\to\infty$ 趋零。得到 $\limsup_n s_n\le\sum_{j\ge N}\gamma_j$，再令 $N\to\infty$。

第二种情形，给定 $\varepsilon>0$，选 $N$ 使 $\beta_n\le\varepsilon$ 对 $n\ge N$ 成立。则 $s_{n+1}-\varepsilon\le(1-\alpha_n)(s_n-\varepsilon)$；对两边取正部再递推，有 $(s_{n+1}-\varepsilon)_+\le(s_N-\varepsilon)_+\prod_{j=N}^n(1-\alpha_j)\to0$。故 $\limsup_n s_n\le\varepsilon$，再让 $\varepsilon\downarrow0$ 即可。

## 7.2 从跟踪误差走到选定的解

若 $F=\operatorname{Fix}(T)\ne\varnothing$，由命题 6.2 它是闭凸集，所以锚点到 $F$ 的最近点 $P_Fa$ 存在且唯一。让式（7.1）真的走到这个点，需要分别控制“步子还有多大”和“极限朝哪边偏”。

**定理 7.2（Halpern 迭代的强收敛）。** 在上述设置中设 $F\ne\varnothing$，并假定
$$
\alpha_n\longrightarrow0,\qquad \sum_{n\ge0}\alpha_n=+\infty,\qquad
\sum_{n\ge1}|\alpha_n-\alpha_{n-1}|<\infty .
\tag{7.2}
$$
则对任意初值 $x_0\in C$，式（7.1）在范数下收敛到 $p=P_Fa$。特别地，$\alpha_n=1/(n+2)$ 满足条件。

**证明。** 取 $p=P_Fa$。由 $Tp=p$ 及非扩张性，
$$
\|x_{n+1}-p\|\le\alpha_n\|a-p\|+(1-\alpha_n)\|x_n-p\| .
$$
归纳可知 $\|x_n-p\|\le M=\max(\|a-p\|,\|x_0-p\|)$。于是 $\|a-Tx_n\|\le\|a-p\|+M=:L$。现在对 $n\ge1$ 的两次更新相减，
$$
x_{n+1}-x_n=(1-\alpha_n)(Tx_n-Tx_{n-1})+(\alpha_n-\alpha_{n-1})(a-Tx_{n-1}).
$$
所以 $d_n=\|x_n-x_{n-1}\|$ 满足
$$
d_{n+1}\le(1-\alpha_n)d_n+L|\alpha_n-\alpha_{n-1}|.
\tag{7.3}
$$
由引理 7.1 第一部分和式（7.2），$d_n\to0$。再由
$$
\|x_n-Tx_n\|\le d_{n+1}+\|x_{n+1}-Tx_n\|
\le d_{n+1}+\alpha_nL
$$
得到残差趋零。因此，任何弱收敛子列的极限由引理 6.3 都在 $F$ 中。

接下来记 $h=a-p$。因为 $p$ 是最近点，式（6.1）给出 $\langle h,q-p\rangle\le0$ 对每个 $q\in F$ 成立。应用到迭代的弱极限，便有
$$
\limsup_{n\to\infty}\langle h,x_{n+1}-p\rangle\le0.
\tag{7.4}
$$
具体来说，实数读数是有界的，从达到其上极限的子列中再抽出一条弱收敛子列（仍用第六章援引的 Hilbert 空间有界序列定理）。它的极限 $q$ 在 $F$，所以读数的上极限就是 $\langle h,q-p\rangle\le0$。这里不必事先证明弱极限唯一。

写 $y_n=Tx_n-p$，$u_n=x_{n+1}-p=(1-\alpha_n)y_n+\alpha_n h$，则
$$
\|u_n\|^2
=(1-\alpha_n)^2\|y_n\|^2+2\alpha_n\langle h,u_n\rangle-\alpha_n^2\|h\|^2
\le (1-\alpha_n)\|x_n-p\|^2+2\alpha_n\langle h,x_{n+1}-p\rangle .
$$
用式（7.4）和引理 7.1 第二部分，对 $s_n=\|x_n-p\|^2$ 得 $s_n\to0$。最后，$\alpha_n=1/(n+2)$ 递减到零，其级数是发散的调和级数尾部，而相邻差的绝对值之和为 $\alpha_0=1/2$，故满足全部假设。

锚点之所以选定 $P_Fa$，不是因为每一步都已在向最近点直行。残差先排除不在 $F$ 中的弱聚点；投影不等式再把所有可能的聚点限制在式（7.4）所需要的一侧，最后由平方距离的递推得到范数收敛。

**例题 7.3（折过头后还能回到最近点）。** 在 $\mathbb R^2$ 上取第五章的折叠映射 $T(u,v)=(u,|v|)$，以 $a=(b,-c)$ 为锚点、$x_0=a$，其中 $c>0$。选择 $\alpha_n=1/(n+2)$，求 Halpern 轨道及其极限。

**解。** 第一坐标始终为 $b$。若第二坐标为 $v_n$，令 $w_n=(n+1)v_n$，则由式（7.1）得 $w_{n+1}=-c+|w_n|$ 且 $w_0=-c$。因此
$$
v_n=\begin{cases}
-c/(n+1),&n\text{ 为偶数},\\
0,&n\text{ 为奇数}.
\end{cases}
$$
极限是 $(b,0)$，即上半平面中离锚点最近的点。作对照，若从同一个点出发，直接用第五章的固定参数平均迭代并取 $\alpha>1/2$，第一步的第二坐标为 $(2\alpha-1)c>0$，之后便一直停在该正高度。两种迭代都能得到不动点，但只有锚定轨道保证最近点的选择。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1**　设 $M\subset H$ 为闭线性子空间，$T=P_M$ 为正交投影，取 $C=H$，锚点 $a\in H$，初值 $x_0\in H$。令 $\alpha_n=1/(n+2)$，分别求 $P_Mx_n$ 与 $x_n-P_Mx_n$ 的显式表达式（$n\ge1$），核对极限是否确为 $P_Ma$。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2**　在定理 7.2 的条件下取 $\alpha_n=1/(n+2)$，记 $d_1=\|x_1-x_0\|$，$L=\|a-p\|+\max(\|a-p\|,\|x_0-p\|)$。证明对每个 $n\ge1$，
$$
\|x_n-Tx_n\|
\le\frac{2d_1+L[1+\log(n+1)]}{n+2}.
$$
指出为什么这不等于给出了 $\|x_n-p\|$ 的同阶上界。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3**　分别给出只去掉式（7.2）第一条、只去掉第二条就可能不收敛到 $P_Fa$ 的例子。可分别考虑实线上的 $T(x)=0$ 和 $T(x)=x$，锚点均取 $a=1$。说明留下的两条条件确实成立。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4**　取 $H=C=\mathbb R$，$T(x)=-x$，$a=1$。令 $\alpha_{2k}=1/(k+2)$、$\alpha_{2k+1}=1/(k+2)^2$（$k\ge0$）。检查式（7.2）的三条条件中哪些成立，并证明对任意初值，$x_{2k}\to-1$、$x_{2k+1}\to1$。提示：将两步合在一起，为 $x_{2k}+1$ 写一个带可求和误差的递推。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5**　沿用定理 7.2 的条件。对误差向量 $e_n\in H$，若 $\sum_n\|e_n\|<\infty$，并已知带误差迭代 $y_{n+1}=\alpha_n a+(1-\alpha_n)Ty_n+e_n$ 从 $y_0\in C$ 出发始终留在 $C$，证明它仍强收敛到 $P_Fa$。为何需要在题中确认 $y_n$ 留在 $C$？

</div>
