# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 的解答。** $S$ 是线性的，$B$ 的每个坐标是分别来自两个向量的坐标之积，所以 $B$ 是双线性的。由命题 1.2，三种插入的元数都是 $2$。按式 (1.1)，对任意 $u,v\in\mathbb{R}^2$，
$$
\begin{aligned}
(S\circ_1B)(u,v)&=S(B(u,v))=(u_2v_2,u_1v_1),\\
(B\circ_1S)(u,v)&=B(S(u),v)=(u_2v_1,u_1v_2),\\
(B\circ_2S)(u,v)&=B(u,S(v))=(u_1v_2,u_2v_1).
\end{aligned}
$$
取 $u=(1,0)$、$v=(0,1)$，三个值依次是 $(0,0)$、$(0,1)$、$(1,0)$，两两不同。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 的解答。** 先插 $C$ 时，按定义 1.1，
$$
(F\circ_2 C)(x,t)=F(x,2,t)=2xt.
$$
这一步删除一个外部输入，原第三槽现在是第二槽。因此下一步要用 $\circ_2G$；$\circ_3G$ 不合法，因为这时只有两个槽。所得运算为
$$
((F\circ_2 C)\circ_2 G)(x,y,z)=2x(3yz)=6xyz.
$$
先插 $G$ 时，$(F\circ_3 G)(x,t,y,z)=F(x,t,3yz)=3xtyz$，原第二槽没有移动。因此
$$
((F\circ_3 G)\circ_2 C)(x,y,z)=3x\cdot 2\cdot y\cdot z=6xyz.
$$
这两式也正是命题 1.4 的不同槽规则，其中较早的槽插入了零元运算，所以较晚的槽号从 $3$ 变成 $3+0-1=2$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 的解答。** 第一次插入后，$G$ 的两个槽占据整条输入列的第 $2,3$ 位。因此 $\circ_3H$ 把 $H$ 接到了 $G$ 的原第二槽。此时 $F$ 原第三槽之前共增加了两个输入，编号变成 $5$，所以 $\circ_5K$ 把 $K$ 接到了 $F$ 的原第三槽。

用命题 1.4 的嵌套规则，取 $i=j=2$，先得
$$
T=(F\circ_2(G\circ_2H))\circ_5K.
$$
由命题 1.2，$G\circ_2H$ 是三元运算。对 $F$ 的原第二、第三槽用不同槽规则，位移后的槽号为 $3+3-1=5$，故
$$
T=(F\circ_3K)\circ_2(G\circ_2H).
$$
由式 (1.1)，对任意 $x_1,\ldots,x_6\in V$，
$$
T(x_1,\ldots,x_6)
=F\bigl(x_1,G(x_2,H(x_3,x_4)),K(x_5,x_6)\bigr).
$$

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 的解答。** 设 $e,e'\in P(1)$ 都是单位。由定义 1.5 的左单位规则，$e\circ_1e'=e'$；由右单位规则，$e\circ_1e'=e$。因此 $e=e'$。

定义 1.5 给出的 $\circ_1:P(1)\times P(1)\to P(1)$ 是双线性的。对任意 $a,b,c\in P(1)$，把定义 1.5 所要求的式 (1.3) 用在 $n=m=\ell=1$、$i=j=1$ 的情形，得到
$$
(a*b)*c=(a\circ_1 b)\circ_1 c=a\circ_1(b\circ_1 c)=a*(b*c).
$$
再由两条单位等式，$\mathbf 1*a=a=a*\mathbf 1$，所以 $\mathbf 1$ 是这个一元运算空间中乘法的双侧单位。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 的解答。** 每个坐标都是分别来自两个向量的坐标之积的线性组合，因此 $\mu_\lambda$ 双线性。记 $x=(a,b)$、$y=(c,d)$、$z=(r,s)$。用式 (1.1) 分别展开：
$$
\begin{aligned}
(\mu_\lambda\circ_1\mu_\lambda)(x,y,z)
&=(acr,\lambda acs+(\lambda ad+bc)r),\\
(\mu_\lambda\circ_2\mu_\lambda)(x,y,z)
&=(acr,\lambda a(\lambda cs+dr)+bcr).
\end{aligned}
$$
两值之差是 $(0,(\lambda-\lambda^2)acs)$。若乘法结合，由命题 1.7，这个差对所有输入为零。取 $x=y=(1,0)$、$z=(0,1)$，得到 $\lambda-\lambda^2=0$。反过来，这个条件使差在所有输入上为零。故乘法结合恰在 $\lambda=0$ 或 $\lambda=1$ 时成立。

若 $e=(p,q)$ 是双侧单位，特别地，它得是左单位，即对任意 $(a,b)$ 有
$$
\mu_\lambda(e,(a,b))=(pa,\lambda pb+qa)=(a,b).
$$
取 $(a,b)=(1,0)$ 得 $p=1$、$q=0$，再取 $(a,b)=(0,1)$ 得 $\lambda=1$。当 $\lambda=1$ 时，直接代入可得
$$
\mu_1((1,0),(a,b))=(a,b)=\mu_1((a,b),(1,0)).
$$
所以只有 $\lambda=1$ 时有双侧单位向量，且它只能是 $(1,0)$。这个向量可看作零元运算；它与 $\operatorname{End}(V)$ 的一元单位 $\operatorname{id}_V$ 不是同一个运算。

</div>
