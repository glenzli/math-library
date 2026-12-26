# 习题解答

## 第一章

<div data-mb-solution="ch01-sol01" data-mb-for="ch01-ex01">

**1.1.** 在 $e_1$ 上有
$$
M_xM_y e_1=M_x(e_1+e_x)=e_1+2e_x,\qquad
M_yM_x e_1=a e_1+b e_x.
$$
故必要条件为 $a=1,b=2$，其中数 $2$ 取在 $k$ 中。填入这两个数后，$M_y=\operatorname{Id}+M_x$：对 $e_1$ 成立，对 $e_x$ 则两边都是 $e_1+2e_x$。因此矩阵交换，由定理 1.1 得充分性。

</div>

<div data-mb-solution="ch01-sol02" data-mb-for="ch01-ex02">

**1.2.** 边界除 $x^2,y^2$ 外为 $x^2y,xy^2$，相容的值必须分别是 $a y,b x$，因为关系可以再乘一个变量。这样填表后，$M_xM_y$ 与 $M_yM_x$ 在 $1,x,y,xy$ 的坐标上分别同得 $xy,a y,b x,ab$ 的坐标，因而交换。额外两个边界关系只是原关系分别乘 $y,x$，并不增大理想。于是定理 1.1 给出所需的四元基。

</div>

<div data-mb-solution="ch01-sol03" data-mb-for="ch01-ex03">

**1.3.** $\partial O=\{x,x^3\}$，唯一的矩阵 $M_x$ 经给定归约在两个基向量上都为零，因此没有一对不同的变量能够产生不交换。商却是 $k[x]/(x,x^3)\simeq k$，其中 $x^2=0$。定理要求 $O$ 对单项式因子封闭；这里 $x$ 是 $x^2$ 的因子，却不属于给定 $O$，所以不能用逐次乘法从 $e_1$ 到达 $e_{x^2}$。

</div>

<div data-mb-solution="ch01-sol04" data-mb-for="ch01-ex04">

**1.4.** 在 $e_x$ 上，$M_xM_y e_x=M_x e_y=e_y$，而 $M_yM_x e_x=0$。在实际商中，$x^2 y=0$，但同一元素也等于 $x(xy)=xy=y$，故 $[y]=0$。

</div>

<div data-mb-solution="ch01-sol05" data-mb-for="ch01-ex05">

**1.5.** 只有变量 $x$，所以任意一张表的两两交换条件自动满足。定理给出二维商，乘关系 $[x^2]=a+b[x]$ 以 $[x^n]$ 可得 $[x^{n+2}]=b[x^{n+1}]+a[x^n]$，对 $n\ge0$ 成立。当 $a=b=1$ 时，$[x^2]=1+[x]$、$[x^3]=1+2[x]$，故 $[x^4]=2+3[x]$。这些整数系数均在底域中解释。

</div>

## 第二章

<div data-mb-solution="ch02-sol01" data-mb-for="ch02-ex01">

**2.1.** 由定理 2.1，沿 $k[t]\to C$ 换底后，$1,x,y$ 的像仍为自由 $C$-基。设 $\bar t$ 为 $t$ 的像，则 $M_x$ 三列依次为 $e_x,\bar t e_y,0$，所以 $M_x^2$ 三列为 $\bar t e_y,0,0$。$\bar t\ne0$，而 $e_y$ 为自由基向量，所以 $M_x^2$ 非零；$M_x^3$ 则为零。

</div>

<div data-mb-solution="ch02-sol02" data-mb-for="ch02-ex02">

**2.2.** 乘 $t$ 的映射 $B\to B$ 是单射，因为 $B$ 为整环且 $t\ne0$。与商 $Q=B[x]/(tx,x^2)$ 张量后，在 $B\otimes_B Q\simeq Q$ 的识别下仍是乘 $t$。它杀掉 $[x]$，而 $[x]\ne0$ 可由 $t=0$ 的系数映射到 $k[x]/(x^2)$ 看出。张量未保持该单射，所以 $Q$ 不平坦。

</div>

<div data-mb-solution="ch02-sol03" data-mb-for="ch02-ex03">

**2.3.** 在原基中 $x^2=t y$，因此新三项对原基的矩阵为对角矩阵 $\operatorname{diag}(1,1,t)$。换底到 $B[t^{-1}]$ 后它可逆，所以新三项是自由基。在原底环上它不可逆；例如若新组三项在原底环上也是自由基，特殊化到 $t=0$ 后也应该为基，但其中 $x^2=0$，而 $y$ 未被 $1,x$ 张成。

</div>

<div data-mb-solution="ch02-sol04" data-mb-for="ch02-ex04">

**2.4.** 在 $e_1$ 上比较两种作用顺序得
$$
M_xM_y e_1=d a\,e_1+(c+db)e_x,\qquad
M_yM_x e_1=e\,e_1+f e_x .
$$
所以必要条件是 $e=da,\ f=c+db$。若这两个方程成立，因为 $M_y e_1=c e_1+d e_x$ 且 $M_y e_x$ 等于 $(c\operatorname{Id}+dM_x)e_x$，故 $M_y=c\operatorname{Id}+dM_x$，交换条件成立。由于论证没有除法，此判据在所述任意底环上都有效。

</div>

<div data-mb-solution="ch02-sol05" data-mb-for="ch02-ex05">

**2.5.** 只有一个变量，边界表自动交换，因而 $\mathbb Z[x]/(x^2-2x)$ 为自由秩二。变到 $\mathbb Q$ 后，$e=x/2$ 满足 $e^2=e$；每个元唯一为 $a+b e$，映到 $(a,a+b)$ 给出与 $\mathbb Q\times\mathbb Q$ 的代数同构，逆由 $(u,v)\mapsto u+(v-u)e$ 给出。这个乘积域没有非零幂零元。变到 $\mathbb F_2$ 后，关系为 $x^2=0$，而 $x$ 仍是一个基向量，因此 $\mathbb F_2[x]/(x^2)$ 中有非零幂零元 $[x]$。

</div>
