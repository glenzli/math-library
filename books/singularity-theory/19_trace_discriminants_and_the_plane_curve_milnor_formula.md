# 第十九章　一个迹矩阵怎样把正规化的缺口加倍

同一条约化平面曲线有两套看起来无关的整数：一套用两偏导在原点相交的长度，另一套把每条曲支拉直后，数原环里还缺多少可独立指定的系数。上一章已将第一套数据改写成极交数。本章再迈一步：极交数是一个迹配对的行列式阶，而正规化正好是在同一个分式空间里换了一张更大的整数格。把基在配对的两侧各换一次，就解释了公式里的系数二；余下的修正项会按每一支的投影指数单独结清。

## 19.1　从乘偏导到迹配对

仍设 $f$ 是 $\mathbb C[[x,y]]$ 的约化方程，且 $f(0,y)\not\equiv0$。记 $D=\mathbb C[[x]]$、$K=\mathbb C((x))$，用形式准备定理写 $f=UF$，其中 $F$ 是 $y$ 的 $m_x$ 次首一 Weierstrass 多项式。置
$$
A=\mathbb C[[x,y]]/(f)\simeq D[y]/(F),\qquad A_K=A\otimes_D K .
$$
$A$ 是自由 $D$ 模，基为 $1,y,\ldots,y^{m_x-1}$；$A_K$ 是分离 $K$ 代数，即有限多个分离域扩张的积。对其中的元素 $u$，令 $\operatorname{Tr}(u)$ 表示乘法算子 $v\mapsto uv$ 的 $K$ 线性迹。对一个满秩自由 $D$ 子模 $L\subset A_K$，用任一组 $D$ 基 $\ell_1,\ldots,\ell_{m_x}$ 定义迹判别式的阶
$$
d(L)=\operatorname{ord}_x\det\bigl(\operatorname{Tr}(\ell_i\ell_j)\bigr)_{i,j}.
\tag{19.1}
$$
迹配对非退化：张到含 $F$ 全部根的分裂域后，它成为分量乘积再求和的标准配对。换 $D$ 基行列式只多乘单位的平方，故这个阶与基无关。

**引理 19.1（极交数等于判别式的阶）。** $d(A)=I_0(f,f_y)$。

**证明。** 模 $f$ 后 $f_y=U F_y$，所以所求交数是 $A/ F_y A$ 的复维数。乘 $F_y$ 是 $A$ 上的 $D$ 线性自同态，张到 $K$ 后可逆。由离散赋值环上的 Smith 标准形，其余核的长度就是行列式的 $x$ 阶；因剩余域为 $\mathbb C$，这个长度也就是复维数。

在分裂域中写 $F$ 的互不相同的根为 $\alpha_1,\ldots,\alpha_{m_x}$。乘 $F_y$ 的特征值是 $F_y(\alpha_i)$，而迹配对矩阵在幂次基里的 $ij$ 项是 $\sum_a\alpha_a^{i+j}$（$0\le i,j<m_x$）。后者是 Vandermonde 矩阵与其转置的乘积，故行列式是 $\prod_{a<b}(\alpha_a-\alpha_b)^2$。前者的行列式是 $\prod_i F_y(\alpha_i)$，其中每个无序根对恰出现两次，和迹行列式只差符号。二者的 $x$ 阶相同，所求结论成立。$\square$

## 19.2　正规化中的每一支贡献一个小块

取各支的本原参数 $t_i$，使 $x=t_i^{q_i}$，其中 $q_i\ge1$ 是投影在该支上的阶。由[第十七章](17_reduced_curve_delta_and_separation_accounting.md)，$A$ 的正规化为 $B=\prod_{i=1}^r\mathbb C[[t_i]]$，而 $\delta=\dim_\mathbb C B/A$。$B$ 和 $A$ 张到 $K$ 后是同一个 $A_K$；每支提供 $D$ 基 $1,t_i,\ldots,t_i^{q_i-1}$，所以 $\sum_i q_i=m_x$。

**引理 19.2（正规化的判别式与格指数）。** 有
$$
d(B)=m_x-r,\qquad d(A)=2\delta+d(B).
\tag{19.2}
$$

**证明。** 在第 $i$ 支的分式域中，张量到 $K$ 后得到由 $t_i^{q_i}=x$ 生成的扩张；它的共轭是各 $\zeta t_i$，其中 $\zeta^{q_i}=1$。因此幂的迹在指数不是 $q_i$ 倍数时为零；$\operatorname{Tr}(1)=q_i$，$\operatorname{Tr}(t_i^{q_i})=q_i x$。在 $0$ 至 $q_i-1$ 的幂次基里，第一行列只在常数位留下 $q_i$，其余的块是反对角，反对角元均为 $q_i x$。这给
$$
d(\mathbb C[[t_i]])=q_i-1 .
$$
当 $q_i=1$ 时剩余块为空，阶为零。不同支的乘积为零，整个迹矩阵按支分块，故总阶为 $\sum_i(q_i-1)=m_x-r$。

再取一个 $B$ 的 $D$ 基，用矩阵 $P$ 表示 $A$ 基在此基中的列。迹矩阵满足 $G_A=P^{\mathsf T}G_B P$。由 Smith 标准形，$\operatorname{ord}_x\det P$ 等于 $B/A$ 的长度，即 $\delta$。对行列式取阶，$P$ 在左右各出现一次，给第二个等式。$\square$

**定理 19.3（复形式平面曲线的 Milnor–$\delta$ 公式）。** 若曲线芽约化、分支数为 $r$，则
$$
\mu(f)=2\delta-r+1 .
\tag{19.3}
$$

**证明。** 合并引理 19.1、19.2 得 $I_0(f,f_y)=2\delta+m_x-r$。由 (18.3)，从该数扣去 $m_x-1$ 即为 $\mu(f)$，故获 (19.3)。投影指数因而不出现在最终答案里。$\square$

该等式在复解析曲线中也是经典的 Milnor 数公式，见 [Milnor, *Singular Points of Complex Hypersurfaces*](https://press.princeton.edu/books/paperback/9780691080659/singular-points-of-complex-hypersurfaces) 的平面曲线部分，以及 [Teissier 关于曲线不变量与判别式的讲义](https://www.math.bgu.ac.il/~kernerdm/eTexts/Teissier_Hunting_of_Invariants_Geometry_of_Discriminant.pdf)。本章的 $\mu$ 指偏导商的长度；没有在这里证明该数等于解析 Milnor 纤维的哪个同调秩，也没有把公式推广到正特征。

## 19.3　用合支和判别式计算同一个奇点

**例 19.4。** 取 $f=(y^2-x^3)(y-x^2)$。尖点支 $x=t^2,y=t^3$ 的正规化商只缺 $t$，所以其 $\delta$ 为一；光滑支不缺。尖点上 $y-x^2=t^3-t^4$ 阶为三，故由分支公式，整个曲线 $\delta=1+3=4$。代入 $r=2$ 得 $\mu(f)=7$。

也可先算极交数。两个首一因子的判别式阶分别是 $3$ 和 $0$：二次因子的根差平方是 $4x^3$。两因子之间的根差在总判别式中出现平方，其乘积在符号之外是把二次式代到线性根 $x^2$，等于 $x^4-x^3$，阶为三。所以总判别式阶为 $3+2\cdot3=9$，再扣 $m_x-1=2$ 仍是七。这个平行计算能看见：漏掉不同支之间的根差，就会把正规化缺口整整少算三。

**推论 19.5（合支后的 Milnor 数）。** 若 $f,g$ 都约化且无公共分支，则
$$
\mu(fg)=\mu(f)+\mu(g)+2I_0(f,g)-1 .
\tag{19.4}
$$
**证明。** 第十七章的分支公式把 $\delta(fg)$ 分解为两份 $\delta$ 加上所有跨组交数 $I_0(f,g)$；分支数直接相加，代入 (19.3) 得 (19.4)。$\square$

相交而不重合的多个分支，不应只把各自的 Milnor 数相加。

## 习题

[查看本章题解](SOLUTIONS.md#第十九章)

<div data-mb-exercise="ch19-ex01">

**练习 19.1。** 设 $a,b\ge2$ 互素，对单支 $y^a-x^b=0$ 计算 $d(A)$ 与 $d(B)$，再用迹格比较求 $\delta$。用偏导商的基核对最后得到的 Milnor 数。

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2。** 令 $f=\prod_{j=1}^r(y-c_jx)$，其中 $r\ge1$ 且 $c_j$ 两两不同。直接从根差计算判别式阶，得出 $\delta$ 与 $\mu$；再用分支间交数说明为什么结果不依赖各 $c_j$ 的具体数值。

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3。** 将尖点 $y^2=x^5$ 与光滑支 $y=cx^2$ 合并。分别求 $c\ne0$ 和 $c=0$ 的 Milnor 数，解释连续移动一支为何能让这个数跳变。

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4。** 约化曲线芽重数为 $m$，一次点吹起后，严格变换在例外曲线上落在 $s$ 个不同点 $P$。用第十七章的 $\delta$ 下降公式推出 $\mu_0-\sum_P\mu_P=m(m-1)-s+1$。对 $(y^2-x^5)(y-x)=0$ 作一次吹起并验证。

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5。** 对 $f=(y-x^2)(y+x^2)(y-x)$，在正规化 $D^3$ 中写出 $A$ 的幂次基的列矩阵。求 $B/A$ 的 Smith 不变因子，而不只求 $\delta$，再算 $d(A)$ 和 $\mu$。

</div>
