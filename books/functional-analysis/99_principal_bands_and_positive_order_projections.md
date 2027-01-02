# 第九十九章　主带与主带投影

上一章研究了不交序列的序有界性与范数的序连续性。本章固定格中的正向量 $u$：在函数空间中，$u$ 的非零集合决定相应的支撑限制；在抽象格中，则可用 $u$ 生成的主带及其不交补定义相应的分解。通过截断 $x\wedge nu$ 的序上确界，构造正线性投影，并刻画其像、核及范数。

## 99.1 不交补及其理想性质

沿用第97章的实 Banach 格设定。记 $x\perp y$ 表示 $|x|\wedge|y|=0$。对于子集 $S\subset X$，定义

$$
S^\perp=\{x\in X:x\perp s\text{ 对所有 }s\in S\}.
$$

此处 $\perp$ 表示格不交，区别于 Hilbert 空间的内积正交。称线性子空间 $I$ 为序理想，若 $x\in I$、$|y|\le|x|$ 蕴涵 $y\in I$。下面证明 $S^\perp$ 是序理想。首先，若正向量 $a,b$ 都与 $c\ge0$ 不交，取 $z=(a+b)\wedge c\ge0$。由97.2的正序区间分解，$z=z_1+z_2$，其中 $0\le z_1\le a$、$0\le z_2\le b$；由于 $z_i\le z\le c$，知 $z_1\le a\wedge c=0$、$z_2\le b\wedge c=0$，故 $z=0$。这证明同一不交补中的正元素之和仍与 $c$ 不交。归纳得到正整数倍保持不交，再由 $0\le\lambda a\le na$（$n\ge\lambda\ge0$）及格运算的单调性得到非负实数倍亦保持不交。

若 $x,y\in S^\perp$，由 $|x+y|\le|x|+|y|$ 及上面的正和性质，有 $x+y\in S^\perp$；实数乘法也保持不交，故为线性空间。再由格模支配显然得到序理想性质。根据第97章的格模连续性及 $a\wedge b=(a+b-|a-b|)/2$，格下确界运算连续，所以对 $x_n\in S^\perp$、$x_n\to x$，每个 $s\in S$ 都满足 $|x|\wedge|s|=\lim_n(|x_n|\wedge|s|)=0$。因此 $S^\perp$ 还是范数闭的。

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

还需证明可对上式逐项取上确界。设 $a_n=p_n(x)$、$b_n=p_n(y)$，各自递增且有上确界 $p,q$。则 $p+q$ 是序列 $(a_n+b_n)$ 的上界。若 $v$ 是该序列的任何上界，取 $k=\max(n,m)$ 得 $a_n+b_m\le a_k+b_k\le v$。固定 $m$，由平移保持上确界得 $p+b_m\le v$；再对 $m$ 取上确界得 $p+q\le v$。故 $\sup_n(a_n+b_n)=p+q$。代入上述两个不等式，并利用偶数指标在全部正整数中共尾，得到 $P_u(x+y)=P_ux+P_uy$。对于 $\lambda>0$，

$$
(\lambda x)\wedge nu=\lambda(x\wedge(n/\lambda)u).
$$

正整数参数与 $n/\lambda$ 两组参数在正实轴中彼此共尾，且 $t\mapsto x\wedge tu$ 序递增，故两截断列具有相同上确界。因正数乘法为序同构，得 $P_u(\lambda x)=\lambda P_ux$；$\lambda=0$ 时由 $P_u0=0$ 得等式。现对一般 $x=x_1-x_2$（$x_1,x_2\ge0$），定义 $P_ux=P_ux_1-P_ux_2$。若同一向量有另一正分解，交叉相加得到相等的正向量，再由可加性知此定义无关分解。利用正分解的相加、数乘及交换两个分量处理负标量，知延拓实线性且唯一，得到正线性算子 $0\le P_u\le I$（算子序指在正锥上比较）。

## 99.3 主带投影的像、核与范数

先对 $x\ge0$，写 $p=P_ux$、$q=x-p\ge0$。设 $h=q\wedge u$，则对每个 $n$，

$$
p_n(x)+h\le p+q=x,\qquad p_n(x)+h\le(n+1)u.
$$

故 $p_n(x)+h\le p_{n+1}(x)\le p$。取上确界得 $p+h\le p$，即 $h=0$，所以 $q\in D_u$。

另一方面，任取 $y\in D_u$，其格模与 $u$ 不交，因而由 $p_n(x)\le nu$ 知 $|y|$ 与所有 $p_n(x)$ 不交。令 $z=|y|\wedge p$，则 $z$ 与各 $p_n(x)$ 不交，且二者均不超过 $p$。于是 $z+p_n(x)=z\vee p_n(x)\le p$，故 $0\le z\le p-p_n(x)$ 对所有 $n$ 成立。由 $p=\sup_n p_n(x)$ 知 $p-z$ 为全部 $p_n(x)$ 的上界，故 $p-z\ge p$，即 $z=0$。因此 $p\perp y$ 对任意 $y\in D_u$ 成立，故 $p\in D_u^\perp=B_u$。

所以任意正 $x$ 可写为 $P_ux\in B_u$ 与 $(I-P_u)x\in D_u$ 之和。对一般 $x$ 由正负部分解及两个理想的线性性亦得该分解。由于 $B_u\cap D_u=\{0\}$，这一分解唯一。若 $x\in B_u$，其唯一分解为 $x+0$，故 $P_ux=x$；若 $x\in D_u$，分解为 $0+x$，故 $P_ux=0$。因此

$$
P_u^2=P_u,\qquad \operatorname{ran}P_u=B_u,\quad
\ker P_u=D_u.
$$

故该算子为主带投影。由 $P_u^2=P_u$，得 $(I-P_u)^2=I-P_u$，其像为 $D_u$、核为 $B_u$。二者均为正算子且不超过恒等算子，由 $-|x|\le x\le|x|$ 得 $|P_ux|\le P_u|x|\le|x|$，故 $\|P_u\|\le1$；同理 $\|I-P_u\|\le1$。若 $u\ne0$，由对称的不交关系知 $u\in B_u$，故 $P_uu=u$ 并有 $\|P_u\|=1$。若 $u=0$，则 $B_0=\{0\}$、$D_0=X$，投影 $P_0=0$。非零的补投影同样在其非零像向量处取范数一。

## 99.4 函数空间中的主带投影

在实 $L^p(\mu)$（$1\le p\le\infty$）中，序按几乎处处定义。由98.1知该空间序列 Dedekind 完备。给定 $u,x\ge0$，选取非负代表函数，则 $x\wedge nu$ 几乎处处单调递增至 $x\mathbf1_{\{u>0\}}$（当 $u(t)>0$ 时最终等于 $x(t)$，当 $u(t)=0$ 时恒为零）。该极限由 $x$ 序支配，故仍属于同一 $L^p$ 空间。它为所有截断函数的上界；任一其他上界在剔除可数个例外零集后同时支配全部截断函数，故支配此极限。由此知逐点极限的等价类为格上确界，因此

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
