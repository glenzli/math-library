# 第二百九十七章　齐次多项式的 Hessian 符号与秩二拟阵：一个正方向怎样控制整个正正交域的凹性？

实稳定多项式给随机基提供了强有力的负相关性质，但一般拟阵不一定有行列式型的稳定基多项式。为了研究更广泛的拟阵基多项式的对数凹性，可以直接控制二阶导数矩阵的谱符号。如果 Hessian 至多拥有一个正特征值，而多项式又是齐次正值函数，那么沿径向的已知正方向会限制所有横向二阶导数。秩二拟阵的基多项式尤其适合作为起点，因为它的 Hessian 就是一个完全多部图的邻接矩阵。

## 297.1 一个正方向所给的反向 Cauchy–Schwarz 不等式

设 $H$ 是实对称矩阵。称它至多有一个正方向，指其正特征值按重数计至多有一个；等价地，不存在二维子空间使二次型 $v^{\mathsf T}Hv$ 在其所有非零向量上均严格正。等价性可由对称矩阵的正交对角化得到：若有两个正特征值，取对应特征向量张成的子空间；反之若有二维正子空间，它与非正特征向量张成的余维至多一的子空间必有非零交，矛盾。

**引理。** 若 $H$ 至多有一个正方向，且 $x^{\mathsf T}Hx>0$，则对任意向量 $v$，
$$
 v^{\mathsf T}Hv\le
 \frac{(v^{\mathsf T}Hx)^2}{x^{\mathsf T}Hx}.
 \tag{297.1}
$$

**证明。** 令 $a=(v^{\mathsf T}Hx)/(x^{\mathsf T}Hx)$，把 $v=ax+y$ 分解，使 $y^{\mathsf T}Hx=0$。若 $y^{\mathsf T}Hy>0$，则 $y$ 非零且与 $x$ 线性独立，二者在 $H$ 的二次型下交叉项为零，所以其张成的二维子空间上二次型严格正，违背至多一个正方向的条件。因此 $y^{\mathsf T}Hy\le0$。展开
$$
 v^{\mathsf T}Hv=a^2x^{\mathsf T}Hx+y^{\mathsf T}Hy
 \le a^2x^{\mathsf T}Hx
$$
便得式 (297.1)，证毕。

与正定内积下的通常 Cauchy–Schwarz 不等式不同，式 (297.1) 并不要求 $v^{\mathsf T}Hv$ 为非负。沿着横向方向 $y^{\mathsf T}Hx=0$，它直接说明 $v=y$ 的二次型非正。

## 297.2 齐次函数的 Hessian 与根凹性

设 $f$ 为定义在正正交域 $\mathbb R_{>0}^n$ 上的正值、二次可微齐次函数，次数 $r\ge2$。这里齐次性指 $f(tx)=t^rf(x)$ 对 $t>0$ 成立。记 $g=\nabla f(x)$、$H=\nabla^2 f(x)$。由 Euler 齐次恒等式，
$$
 x^{\mathsf T}g=rf(x),\qquad Hx=(r-1)g,\qquad
 x^{\mathsf T}Hx=r(r-1)f(x)>0 .
 \tag{297.2}
$$
第一式来自对 $t$ 求导在 $t=1$ 处取值；对第一式沿 $x$ 的各坐标求导得到第二式，再左乘 $x^{\mathsf T}$ 得第三式。

**定理。** 在任一正点 $x$，下列条件等价：

1. $H$ 至多有一个正特征值；
2. $\nabla^2(f^{1/r})(x)$ 为负半定；
3. $\nabla^2\log f(x)$ 为负半定。

而且在这些条件下有更强的矩阵不等式
$$
 H\preceq\frac{r-1}{r}\frac{gg^{\mathsf T}}{f(x)},\qquad
 \nabla^2\log f(x)\preceq-\frac{gg^{\mathsf T}}{r f(x)^2}.
 \tag{297.3}
$$
这里 $A\preceq B$ 表示 $B-A$ 为半正定矩阵。

**证明。** 若 $H$ 至多一个正方向，由式 (297.1) 及式 (297.2)，对任意 $v$ 有
$$
 v^{\mathsf T}Hv
 \le\frac{((r-1)v^{\mathsf T}g)^2}{r(r-1)f(x)}
 =\frac{r-1}{r}\frac{(v^{\mathsf T}g)^2}{f(x)}.
$$
这正是式 (297.3) 的第一个不等式。由微分公式
$$
 \begin{aligned}
 \nabla^2(f^{1/r})
 &=\frac{f^{1/r-1}}r\left(H-\frac{r-1}{r}\frac{gg^{\mathsf T}}f\right),\\
 \nabla^2\log f&=\frac Hf-\frac{gg^{\mathsf T}}{f^2},
 \end{aligned}
$$
第一条件立即推出第二和第三，而且第二个矩阵上界也成立。

反过来，若第二条件成立，则 $H$ 在超平面 $g^{\mathsf T}v=0$ 上的二次型非正；第三条件成立也有同样推论。由于 $x^{\mathsf T}g=rf(x)>0$，$g\ne0$，该超平面确为余维一。若 $H$ 有两个正特征值，则其二维正子空间必与这个超平面有非零交，矛盾。所以任一条件都推出第一，证明完毕。

若上述条件对正正交域内每点成立，则 $f^{1/r}$ 与 $\log f$ 都是凹函数，因为该区域凸且 Hessian 负半定。这说明只要从组合结构推出 Hessian 的正特征值数受限，就能得到整个函数的凹性结论。

## 297.3 秩二拟阵的完全多部 Hessian

设 $M$ 为有限秩二拟阵，地面集中先去掉环（从不属于任何基的元素）。称两个不同非环元素平行，若二者所成二元集相关。平行关系加上相等构成等价关系：传递性来自秩次模性，若 $\operatorname{rk}\{a,b\}=\operatorname{rk}\{b,c\}=1$，又非环 $b$ 的秩为一，则
$$
 \operatorname{rk}\{a,b,c\}+\operatorname{rk}\{b\}
 \le\operatorname{rk}\{a,b\}+\operatorname{rk}\{b,c\}=2,
$$
从而三元集的秩至多一，$a,c$ 平行或相等。非环元素分成平行类 $P_1,\ldots,P_s$，其中 $s\ge2$。任意两个来自不同类的元素形成独立二元集，因拟阵秩二，恰为一个基；同类元素不能形成基。

定义无权基生成多项式
$$
 f_M(x)=\sum_{I\text{ 为基}}\prod_{i\in I}x_i
       =\sum_{1\le a<b\le s}
         \left(\sum_{i\in P_a}x_i\right)
         \left(\sum_{j\in P_b}x_j\right).
$$
它的 Hessian $H$ 与 $x$ 无关：同类指标的对应条目为零，不同类为一。对任意 $v$，设 $u_a=\sum_{i\in P_a}v_i$，则
$$
 v^{\mathsf T}Hv=\sum_{a\ne b}u_a u_b
 =\left(\sum_a u_a\right)^2-\sum_a u_a^2.
 \tag{297.4}
$$
在余维一的超平面 $\sum_i v_i=0$ 上，右侧就是 $-\sum_a u_a^2\le0$。任何二维正子空间与此超平面必有非零交，故 $H$ 至多一个正方向。由于 $s\ge2$，$f_M(x)>0$ 对正点成立，而式 (297.2) 又给出一个真正的正方向 $x$，所以恰有一个正特征值。由上节定理可知，该秩二拟阵的 $\sqrt{f_M}$ 与 $\log f_M$ 都在正正交域凹。若原拟阵有环，则这些坐标不出现在多项式中，只给 Hessian 增加零行零列，不影响结论。

这一证明不要求拟阵具有实矩阵表示；完全多部结构本身足以控制 Hessian。这一性质将成为下一章任意秩拟阵基多项式凹性的归纳起点。

## 习题

<div data-mb-exercise="ch297-ex01">

取 $H=\operatorname{diag}(2,-1,-3)$ 与 $x=(1,0,0)$，对任意 $v=(a,b,c)$ 核对式 (297.1)，并求何时等号成立。

</div>

<div data-mb-exercise="ch297-ex02">

对齐次多项式 $f(x,y,z)=xyz$，在点 $(1,1,1)$ 写出 $g,H$，核对式 (297.2)，并计算 $H$ 的全部特征值。

</div>

<div data-mb-exercise="ch297-ex03">

设正值齐次二次函数 $f$ 的 Hessian 在某点有两个正特征值。证明该点的 $\nabla^2\log f$ 不可能为负半定，并解释为什么应选取与梯度正交的方向。

</div>

<div data-mb-exercise="ch297-ex04">

秩二拟阵的三个平行类为 $\{1,2\},\{3\},\{4\}$。写出全部基和 Hessian 矩阵。对向量 $(1,-1,2,-2)$，用式 (297.4) 求其二次型。

</div>

<div data-mb-exercise="ch297-ex05">

在秩二拟阵的非环元素空间中，若平行类数为 $s$、元素总数为 $n$，证明 Hessian 的核空间恰由所有平行类的坐标和均为零的向量构成，进而其正、负、零特征值数分别为 $1,s-1,n-s$。

</div>
