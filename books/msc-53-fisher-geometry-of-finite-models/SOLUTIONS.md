# 习题解答

## 第一章

<div data-mb-solution="fgm01-simplex-matrix-answer" data-mb-for="fgm01-simplex-matrix">

**解答 1.1。** 坐标方向 $(u,v)$ 在三概率坐标中变成 $(u,v,-u-v)$。代入 Fisher 平方范数，得到 $u^2/a+v^2/b+(u+v)^2/c$，故矩阵为

$$
 G=\begin{pmatrix}1/a+1/c&1/c\\1/c&1/b+1/c\end{pmatrix}.
$$

它的行列式为 $1/(ab)+1/(ac)+1/(bc)=(a+b+c)/(abc)=1/(abc)$。

</div>

<div data-mb-solution="fgm01-bernoulli-distance-answer" data-mb-for="fgm01-bernoulli-distance">

**解答 1.2。** $p=\sin^2 s$ 给 $dp=2\sin s\cos s\,ds$ 和 $p(1-p)=\sin^2s\cos^2s$，所以度量为 $4\,ds^2$。在开区间上，任意连接端点的路径的总变化量至少为端点差的绝对值，单调路径达到下界。因而 Fisher 距离为 $2|s_q-s_p|$。题设数据给 $s_p=\pi/6$、$s_q=\pi/3$，故距离为 $\pi/3$。

</div>

<div data-mb-solution="fgm01-product-coordinates-answer" data-mb-for="fgm01-product-coordinates">

**解答 1.3。** 记两次结果为 $X,Y\in\{0,1\}$。由于概率分解为两因子，沿 $p$ 的得分只由 $X$ 决定，为 $X/p-(1-X)/(1-p)$。它按第一个 Bernoulli 分布求均值为零，平方均值为 $1/p+1/(1-p)=1/(p(1-p))$。沿 $q$ 的得分只由 $Y$ 决定，类似给平方均值 $1/(q(1-q))$。独立性使得分乘积的期望等于两个均值之积，为零。因此 Fisher 矩阵为

$$
 \begin{pmatrix}1/(p(1-p))&0\\0&1/(q(1-q))\end{pmatrix}.
$$

</div>

<div data-mb-solution="fgm01-merge-outcomes-answer" data-mb-for="fgm01-merge-outcomes">

**解答 1.4。** 原分布为 $(p_1,p_2,p_3)$ 时，切向量 $u$ 的合并像为 $(u_1+u_2,u_3)$。第三个结果的平方范数贡献 $u_3^2/p_3$ 保持。对前两项，由 Cauchy–Schwarz，

$$
 \frac{(u_1+u_2)^2}{p_1+p_2}\le\frac{u_1^2}{p_1}+\frac{u_2^2}{p_2}.
$$

这里把和写成 $(u_1/\sqrt{p_1})\sqrt{p_1}+(u_2/\sqrt{p_2})\sqrt{p_2}$。等号当且仅当这两个坐标向量成比例，即 $u_1/p_1=u_2/p_2$。所以只有在合并前两项的对数概率变化一样时，合并才不使平方范数减小。

</div>

<div data-mb-solution="fgm01-explicit-spherical-path-answer" data-mb-for="fgm01-explicit-spherical-path">

**解答 1.5。** 两个单位向量分别为 $P=(1/\sqrt2,1/2,1/2)$ 与 $Q=(1/2,1/\sqrt2,1/2)$，内积为 $\sqrt2/2+1/4$。所以距离为 $2\arccos(\sqrt2/2+1/4)$。由定理 1.3 的路径公式，当 $t=1/2$ 时 $P,Q$ 的系数相同且为正，因此中点的单位向量为 $(P+Q)/\|P+Q\|$。它每一分量均正，逐分量平方后得到完全支持的概率向量。

</div>

## 第二章

<div data-mb-solution="fgm02-logistic-hessian-answer" data-mb-for="fgm02-logistic-hessian">

**解答 2.1。** 对数配分函数为 $\log(1+e^\theta)$，成功概率为 $p=e^\theta/(1+e^\theta)$。求导得 $\psi'(\theta)=p$，$\psi''(\theta)=e^\theta/(1+e^\theta)^2=p(1-p)$。又 $dp=p(1-p)\,d\theta$，从而

$$
 p(1-p)\,d\theta^2=\frac{dp^2}{p(1-p)}.
$$

右式正是以成功概率为坐标时的 Bernoulli 度量。

</div>

<div data-mb-solution="fgm02-redundant-statistics-answer" data-mb-for="fgm02-redundant-statistics">

**解答 2.2。** 对 $u=(1,-1)$，有 $u\cdot T_i=0$ 对全部三个结果成立。所以将 $\theta$ 改为 $\theta+tu$ 时，每个权重的指数和配分函数都不变，分布完全相同。由定理 2.1，$u$ 的 Fisher 平方范数为零。另一方面，取 $v=(1,1)$，三个 $v\cdot T_i$ 的值依次为 $0,2,4$，且三结果均有正概率，故方差严格正。矩阵为二维且存在一维零方向又并非全零，因此秩为一。

</div>

<div data-mb-solution="fgm02-three-level-variance-answer" data-mb-for="fgm02-three-level-variance">

**解答 2.3。** 在 $\theta=0$ 时三权重都是 $1$，故 $\psi(0)=\log3$，三点以各 $1/3$ 的概率出现。其均值为 $(0+1+2)/3=1$，所以 $\psi'(0)=1$。二阶矩为 $(0^2+1^2+2^2)/3=5/3$，减去均值平方后方差为 $2/3$，即 $\psi''(0)=2/3$。因此 $D(p(0)\Vert p(h))=h^2/3+o(h^2)$，二阶系数为 $1/3$。

</div>

<div data-mb-solution="fgm02-asymmetric-kl-answer" data-mb-for="fgm02-asymmetric-kl">

**解答 2.4。** 用两结果的概率逐项求和，得

$$
\begin{aligned}
 D(p\Vert q)&=\tfrac14\log(1/2)+\tfrac34\log(3/2)
              =\tfrac34\log 3-\log 2,\\
 D(q\Vert p)&=\tfrac12\log 2+\tfrac12\log(2/3)
              =\log 2-\tfrac12\log 3 .
\end{aligned}
$$

第二式减第一式为 $2\log 2-\tfrac54\log 3=\tfrac14\log(256/243)>0$，所以 $D(q\Vert p)>D(p\Vert q)$。交换顺序更改了作为权重的分布。

</div>

<div data-mb-solution="fgm02-categorical-dual-answer" data-mb-for="fgm02-categorical-dual">

**解答 2.5。** 三项未归一化权重为 $(e^{\theta_1},e^{\theta_2},1)$，所以 $a/c=e^{\theta_1}$、$b/c=e^{\theta_2}$，有 $\theta=(\log(a/c),\log(b/c))$。均值 $\eta=\sum_i p_iT_i=(a,b)$。两个随机坐标是互斥的指示变量，所以 Hessian 的两个对角项分别为 $a(1-a),b(1-b)$，交叉协方差为 $-ab$。其行列式为 $ab((1-a)(1-b)-ab)=abc$。倒矩阵为

$$
 \frac1{abc}
 \begin{pmatrix}b(1-b)&ab\\ab&a(1-a)\end{pmatrix}
 =\begin{pmatrix}1/a+1/c&1/c\\1/c&1/b+1/c\end{pmatrix}.
$$

等号中的化简使用 $1-b=a+c$、$1-a=b+c$。均值坐标恰由前两个结果的概率给出，所以所得矩阵与解答 1.1 一致。

</div>
