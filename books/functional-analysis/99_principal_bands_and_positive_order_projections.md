# 第九十九章　主带与正序投影

上一章研究了不交序列的序有界性与范数的序连续性。本章固定格中的正向量 $u$：在函数空间中，$u$ 的非零集合决定相应的支撑限制；在抽象格中，则可用 $u$ 生成的主带及其不交补定义相应的分解。通过截断 $x\wedge nu$ 的序上确界，构造正线性投影，并刻画其像、核及范数。

## 99.1 不交补及其理想性质

沿用第97章的实 Banach 格设定。记 $x\perp y$ 表示 $|x|\wedge|y|=0$。对于子集 $S\subset X$，定义

$$
S^\perp=\{x\in X:x\perp s\text{ 对所有 }s\in S\}.
$$

此处符号表示格不交，区别于 Hilbert 空间的内积正交。称线性子空间 $I$ 为序理想，若 $x\in I$ 且 $|y|\le|x|$ 能推出 $y\in I$。首先证明 $S^\perp$ 为序理想。若正向量 $a,b$ 都与 $c\ge0$ 不交，则对 $0\le z\le a+b,c$，由第97章的正序区间分解，写 $z=z_1+z_2$、$0\le z_1\le a$、$0\le z_2\le b$。又有二者均不超过 $z$，从而不超过 $c$，所以 $z_1=z_2=0$。这证明 $(a+b)\wedge c=0$。由归纳，正整数倍也保持不交；任意非负实数倍均由某个整数倍序支配，故同样保持不交。

若 $x,y\in S^\perp$，由 $|x+y|\le|x|+|y|$ 及上面的正和性质，有 $x+y\in S^\perp$；实数乘法也保持不交，故为线性空间。再由格模支配显然得到序理想性质。根据第97章的格运算连续性，$S^\perp$ 还是范数闭的。

对固定 $u\in X_+$，记 $D_u=\{u\}^\perp$、$B_u=\{u\}^{\perp\perp}$。后者称为 $u$ 生成的主带。二者都是闭序理想，并且 $B_u\cap D_u=\{0\}$：同时属于二者的任一元素与自身不交，因此其格模为零。

## 99.2 主带投影的构造

以下设 $X$ 具有序列 Dedekind 完备性，即每个非空有序上界的可数集合有上确界。对 $x\ge0$ 定义

$$
p_n(x)=x\wedge nu,\qquad P_u x=\sup_{n\ge1}p_n(x).
$$

由于 $p_n(x)$ 递增且以 $x$ 为上界，上述上确界存在，$0\le P_ux\le x$。以下证明 $P_u$ 在正锥上的可加与齐次。对任意正向量 $x,y$，

$$
(x+y)\wedge nu\le(x\wedge nu)+(y\wedge nu)\le(x+y)\wedge 2nu.
$$

证明左端不等式：将 $z=(x+y)\wedge nu$ 正分解成 $z=z_1+z_2$，其中 $z_1\le x,z_2\le y$，且由于 $z_i\le z\le nu$，故 $z_1\le x\wedge nu,z_2\le y\wedge nu$。右端不等式成立，因为两个加数的和既不超过 $x+y$，也不超过 $2nu$。

递增且有上确界的两序列的逐项和，其上确界等于两个上确界之和：任一共同上界也为 $p_n(x)+p_m(y)$的上界（取两指标中的较大者），分别对 $n,m$ 取上确界即得。由此对上式取上确界，并注意偶数指标与全部正整数指标有相同上确界，得到 $P_u(x+y)=P_ux+P_uy$。对于 $\lambda>0$，

$$
(\lambda x)\wedge nu=\lambda(x\wedge(n/\lambda)u).
$$

参数 $n/\lambda$ 与正整数参数彼此共尾，故对应截断列的上确界相同。因此 $P_u(\lambda x)=\lambda P_ux$，$\lambda=0$ 时也显然。对一般 $x=x_1-x_2$（$x_1,x_2\ge0$），定义差 $P_ux=P_ux_1-P_ux_2$，由正锥可加性知与分解选择无关。由此得到正线性算子 $0\le P_u\le I$（此序表示算子在正锥上的比较）。

## 99.3 像与核的精确辨认

先对 $x\ge0$，写 $p=P_ux$、$q=x-p\ge0$。设 $h=q\wedge u$，则对每个 $n$，

$$
p_n(x)+h\le p+q=x,\qquad p_n(x)+h\le(n+1)u.
$$

故 $p_n(x)+h\le p_{n+1}(x)\le p$。取上确界得 $p+h\le p$，即 $h=0$，所以 $q\in D_u$。

另一方面，任意 $y\in D_u$ 的格模与 $u$ 不交，因而与每个 $p_n(x)\le nu$ 不交。令 $z=|y|\wedge p$。由于 $z\perp p_n(x)$，有 $z+p_n(x)=z\vee p_n(x)\le p$，故 $z\le p-p_n(x)$ 对所有 $n$ 成立。右侧的下确界为零（由 $p$ 是上确界的定义），因此 $z=0$。故 $p$ 与所有 $D_u$ 中的元素不交，即 $p\in B_u$。

所以任意正 $x$ 可写为 $P_ux\in B_u$ 与 $(I-P_u)x\in D_u$ 之和。对一般 $x$ 由正负部分解及两个理想的线性性亦得该分解。由于 $B_u\cap D_u=\{0\}$，这一分解唯一。若 $x\in B_u$，其唯一分解为 $x+0$，故 $P_ux=x$；若 $x\in D_u$，分解为 $0+x$，故 $P_ux=0$。因此

$$
P_u^2=P_u,\qquad \operatorname{ran}P_u=B_u,\quad
\ker P_u=D_u.
$$

故该算子为主带投影，并且 $I-P_u$ 也为正投影。由 $-|x|\le x\le|x|$ 和正性，可得 $|P_ux|\le P_u|x|\le|x|$，因而 $\|P_u\|\le1$；同理 $\|I-P_u\|\le1$。若 $u\ne0$，则 $u\in B_u$（按定义），$P_uu=u$，所以 $\|P_u\|=1$。$u=0$ 时 $P_u=0$。

## 99.4 函数空间中的解释

在实 $L^p(\mu)$（$1\le p\le\infty$）中，采用几乎处处的序。若 $u\ge0$，则对任意 $x\ge0$，函数 $x\wedge nu$ 几乎处处递增至 $x\mathbf1_{\{u>0\}}$，该极限由 $x$ 序支配并属于同一 $L^p$ 空间。该逐点极限就是序上确界，因此

$$
P_u x=x\mathbf1_{\{u>0\}},\qquad (I-P_u)x=x\mathbf1_{\{u=0\}}.
$$

一般实 $x$ 由线性性仍得到同一结果。例如在 $L^2(0,1)$ 中令 $u(t)=t\mathbf1_{(0,1/2)}(t)$，则 $u$ 的主带就是所有几乎处处在 $(1/2,1)$ 为零的函数。主带投影仅依赖 $u$ 的非零集合。因此抽象主带投影在该函数空间中等于按此集合限制函数的算子。

## 99.5 习题

<div data-mb-exercise="ch99-ex01">

用正序区间分解证明两个正向量均与 $c$ 不交时，它们的和仍与 $c$ 不交，并由此证明任意集合的不交补为闭序理想。

</div>

<div data-mb-exercise="ch99-ex02">

对正向量 $x,y,u$ 严格证明 $(x+y)\wedge nu\le (x\wedge nu)+(y\wedge nu)\le(x+y)\wedge2nu$，进而证明 $P_u$ 在正锥上可加、正齐次。

</div>

<div data-mb-exercise="ch99-ex03">

设 $p=P_ux$、$x\ge0$，证明 $x-p$ 与 $u$ 不交，且 $p\in B_u$。

</div>

<div data-mb-exercise="ch99-ex04">

利用唯一不交补分解证明 $P_u^2=P_u$ 及其像与核，并证明 $P_u$ 与 $I-P_u$ 都是范数不超过一的正投影。

</div>

<div data-mb-exercise="ch99-ex05">

在 $L^2(0,1)$ 上取 $u(t)=t\mathbf1_{(0,1/2)}$、$x(t)=1-t$。求 $P_ux$、$(I-P_u)x$ 及两者范数的平方，核对它们的和等于 $\|x\|_2^2$。

</div>

[本章习题解答](SOLUTIONS.md#第九十九章)
