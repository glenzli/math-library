# 第二十四章　平面吹起后，例外曲线怎样逐阶改变 Euler 特征

给射影平面的一个点加一次相切条件，表面上只是少一个系数；如果要求更高阶地消失，被删掉的系数却会成排增加。吹起把这种变化转成例外曲线上一条线丛的 Euler 特征。为了避免把虚拟维数误认成截面数，我们先分开两件事：拉回平面线丛不改变上同调，而减去例外曲线会改变 Euler 特征。前一件事由两张仿射图直接检验，后一件事由一条限制正合列完成，两边都不必预先调用曲面的 Riemann–Roch 公式。

## 24.1　两张图说明拉回为什么不添上同调

令 $k$ 为代数闭域，$\pi:X\to\mathbf P^2_k$ 是在互异的点 $p_1,\ldots,p_r$ 的吹起，$E_i$ 为对应例外曲线，$H$ 为平面一条直线类的拉回。每个 $p_i$ 附近可取含它的标准仿射平面，再缩到不含其他吹起点的主开集。在只吹起仿射平面原点的模型中，两张仿射图的坐标为
$$
(x,t),\quad y=xt;\qquad (y,s),\quad x=ys,
$$
在重叠上 $s=t^{-1}$。这同[第十一章](11_blowing_up_a_plane_point_and_its_intersections.md)的图一致。一般吹起的仿射图定义可参看 [Stacks Project, Blowing up](https://stacks.math.columbia.edu/tag/01OF)。

**引理 24.1（结构层的两图计算）。** $\pi_*\mathcal O_X=\mathcal O_{\mathbf P^2}$ 且 $R^q\pi_*\mathcal O_X=0$ 对 $q>0$ 成立。因此 $H^q(X,\mathcal O_X(dH))\simeq H^q(\mathbf P^2,\mathcal O(d))$ 对所有整数 $d$ 成立。

**证明。** 在重叠的环 $k[x,t,t^{-1}]$ 中看基单项式 $x^\ell t^a$，其中 $\ell\ge0,\ a\in\mathbb Z$。它属于第一张图当且仅当 $a\ge0$，属于第二张图当且仅当 $a\le\ell$，后一判断来自
$$
y^\ell s^{\,\ell-a}=x^\ell t^a .
$$
因而每个单项式都来自至少一张图，Čech 差映射满。两环之交由 $0\le a\le\ell$ 的项张成，恰是以原坐标所写的 $k[x,y]$，因为 $x^\ell t^a=x^{\ell-a}y^a$。两张图及交集均仿射，拟凝聚层可由此 Čech 复形算上同调，故全局函数如上且正次消失。对来自基底的函数作局部化保正合，所以同样结论也成立于基底下方的主开集，在不吹起的开集上则为恒等映射。由此得到所需的直像层及高次直像层。把 $\mathcal O(d)$ 在基底局部平凡化，以上计算同样给 $\pi_*\mathcal O_X(dH)=\mathcal O(d)$ 和高次直像消失，Leray 谱序列只剩一行，给出最后的同构。$\square$

## 24.2　每次减去一条例外曲线

用多项式约定 $\binom{u}{2}=u(u-1)/2$，即使整数 $u$ 为负也如此。射影直线有 $\chi(\mathcal O_{\mathbf P^1}(m))=m+1$；这是由两张标准仿射图的 Laurent 单项式直接得到的：$m\ge0$ 时零次有 $m+1$ 个基，$m\le-2$ 时一次有 $-m-1$ 个基，$m=-1$ 两次均为零。射影平面上 $\chi(\mathcal O)=1$，例如由标准三仿射图的零次数 Čech 计算；一般射影空间的逐单项式计算可查 [Stacks Project, Cohomology of projective space](https://stacks.math.columbia.edu/tag/01XS)。限制到平面里一条线给出
$$
0\longrightarrow\mathcal O(d-1)\longrightarrow\mathcal O(d)
 \longrightarrow\mathcal O_{\mathbf P^1}(d)\longrightarrow0 ,
$$
所以 Euler 特征每向上走一次增加 $d+1$。由 $d=0$ 朝两个方向递推，得 $\chi(\mathcal O_{\mathbf P^2}(d))=\binom{d+2}{2}$。

**定理 24.2（吹起上的 Euler 特征）。** 对任意整数 $d,m_1,\ldots,m_r$，置 $D=dH-\sum_i m_i E_i$。有
$$
\chi(\mathcal O_X(D))
=\binom{d+2}{2}-\sum_i\binom{m_i+1}{2}
=1+\frac{D\cdot(D-K_X)}2 .
\tag{24.1}
$$

**证明。** 用 $E_i\simeq\mathbf P^1$，$H|_{E_i}$ 平凡，$E_j$ 对 $j\ne i$ 与之不交，且 $\mathcal O_X(E_i)|_{E_i}=\mathcal O_{\mathbf P^1}(-1)$。因此限制层 $\mathcal O_{E_i}(D)$ 是 $\mathcal O_{\mathbf P^1}(m_i)$。从正合列
$$
0\longrightarrow \mathcal O_X(D-E_i)
\longrightarrow \mathcal O_X(D)
\longrightarrow \mathcal O_{E_i}(D)\longrightarrow0
$$
读出：将 $m_i$ 改为 $m_i+1$ 时，$\chi$ 减去 $m_i+1$。由于基点 $m_1=\cdots=m_r=0$ 的值已由引理 24.1 确定，各个整数参数可向正或负两个方向递推，得到第一式。第二式由相交型 $H^2=1,E_i^2=-1,H\cdot E_i=E_i\cdot E_j=0$（$i\ne j$）和 $K_X=-3H+\sum_iE_i$ 得到。后一公式也可从局部 $dx\wedge dy=x\,dx\wedge dt$ 看每次吹起使典范除子多一个例外曲线。于是 $D^2=d^2-\sum_i m_i^2$、$D\cdot K_X=-3d+\sum_i m_i$，代入即得。$\square$

**例 24.3（同一个公式容纳负的系数）。** 只吹起一个点时，$D=2E$ 对应 $d=0,m=-2$，式 (24.1) 给 $\chi=0$；$D=E$ 的 Euler 特征却为 $1$。因为再添一条 $E$ 时限制层变成 $\mathcal O_E(-2)$，它的 Euler 特征为 $-1$。负系数不能在递推中简单当成零，也不能仅从 $\chi=0$ 断言没有截面。

## 习题

[查看本章题解](SOLUTIONS.md#第二十四章)

<div data-mb-exercise="ch24-ex01">

**练习 24.1。** 在引理 24.1 的重叠环中，分别判定 $x^2t^{-3},x^3t^2,x^2t^5$ 可以在哪张图中写出。可来自两张图的项须改写成原平面的坐标。

</div>

<div data-mb-exercise="ch24-ex02">

**练习 24.2。** 若吹起三个点，取 $D=2H-2E_1+2E_3$。分别用递推所得式与相交式计算 $\chi$，检查负的 $m_3$ 产生的项。

</div>

<div data-mb-exercise="ch24-ex03">

**练习 24.3。** 只吹起一个点，用限制正合列计算 $\mathcal O_X(E)$ 和 $\mathcal O_X(2E)$ 的各次上同调维数，不只给出 Euler 特征。

</div>

<div data-mb-exercise="ch24-ex04">

**练习 24.4。** 对六点吹起计算 $\chi(\mathcal O_X(-mK_X))$ 的二次多项式。这个计算是否需要假定六点处在一般位置？

</div>

<div data-mb-exercise="ch24-ex05">

**练习 24.5。** 不用 Serre 对偶，直接由第一种公式验证 $\chi(\mathcal O_X(D))=\chi(\mathcal O_X(K_X-D))$。写出左、右两份整数参数之间的变换。

</div>
