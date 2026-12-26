# 习题解答

## 第一章

<div data-mb-solution="jet01-taylor-table-answer" data-mb-for="jet01-taylor-table">

**解答 1.1。** 在原点，按阶数排列的导数表为

$$
 \begin{array}{c|rrrrrr}
 \text{条目} & f & f_x & f_y & f_{xx} & f_{xy} & f_{yy}\\ \hline
 \text{数值} & 2 & 1 & -3 & 0 & 2 & 2 .
 \end{array}
$$

加上的两个单项式都是三次的，到二阶为止，求导后仍有正次数，所以在原点为零。新旧函数的二阶射流相同。取 $\partial_x^3$ 可区分三阶射流。原函数的这一项为零，而 $\partial_x^3(x^3+xy^2)=6$。

</div>

<div data-mb-solution="jet01-dimension-answer" data-mb-for="jet01-dimension">

**解答 1.2。** 对每一个纤维分量，阶数为 $0,1,2,3$ 的不同指标个数分别为 $1,2,3,4$。例如总阶数为 $k$ 时，第一分量可以从 $0$ 到 $k$，第二分量随即定为 $k$ 减去第一分量。因而 $J^3E$ 有两个底坐标与 $3(1+2+3+4)=30$ 个截面条目，总维数为 $32$。截断到 $J^2E$ 时，每个分量的 $(3,0),(2,1),(1,2),(0,3)$ 四个条目可自由改变，所以仿射纤维维数为 $3\cdot4=12$。

</div>

<div data-mb-solution="jet01-calculate-change-answer" data-mb-for="jet01-calculate-change">

**解答 1.3。** 在新图中 $x=y/3$，故 $y=3$、$v=u+x^2=3$。沿截面用 $\frac{d}{dy}=\frac13\frac{d}{dx}$，得到

$$
 v_y=\frac{u_x+2x}{3},\qquad
 v_{yy}=\frac{u_{xx}+2}{9}.
$$

代入旧表后，新表为 $(3,3,1/3,2/3)$。分母 $9$ 来自两次底变量换元，而分子中的 $2$ 来自坐标变换的二阶项。

</div>

<div data-mb-solution="jet01-no-natural-origin-answer" data-mb-for="jet01-no-natural-origin">

**解答 1.4。** 自同构保持底变量，在原点给 $u(0)$ 增加 $c\,0^2=0$，给 $u_x(0)$ 增加 $2c\,0=0$，所以把所固定的一阶射流送到自身。它给二阶坐标 $q$ 增加 $2c$。取任意非零 $c$，就有 $q+2c\ne q$。因而纤维虽可在一套坐标里选取 $q=0$，这个射流并不被这些自同构共同固定。

</div>

<div data-mb-solution="jet01-splitting-answer" data-mb-for="jet01-splitting">

**解答 1.5。** 给定取值为 $e$ 的截面，$\pi\circ s=\mathrm{id}$ 蕴含 $D\pi_e\circ Ds_a=\mathrm{id}_{T_aM}$。在适配坐标中，$D\pi_e$ 是 $(h,k)\mapsto h$，所以它的任一线性右逆都是 $h\mapsto(h,Ph)$，其中 $P$ 是一个线性映射。选取适配图里的纤维值 $u_0$ 对应于 $e$，令局部截面分量为 $f(x)=u_0+P(x-a)$，在足够小的邻域内它就给出相应右逆。两个截面有同一个右逆，当且仅当它们在共同图中有相同的一阶导数。其值已固定为 $e$，于是它们有相同的一阶射流，证明双射。

两个右逆 $L_1,L_2$ 之差满足 $D\pi_e(L_1-L_2)=0$，故 $L_1-L_2$ 取值于 $V_eE$。任意 $A:T_aM\to V_eE$ 加到一个右逆上仍是右逆，这就是一阶截断纤维的仿射结构。

</div>

## 第二章

<div data-mb-solution="jet02-contact-values-answer" data-mb-for="jet02-contact-values">

**解答 2.1。** 记坐标为 $(x,u,p,q)$，两形式是 $\theta_0=du-p\,dx$ 和 $\theta_1=dp-q\,dx$。给定的 $\sigma$ 拉回第一式为 $\cos x\,dx-\cos x\,dx=0$，拉回第二式为 $-\sin x\,dx+\sin x\,dx=0$，故它正是 $u=\sin x$ 的二阶延长。最后一项改零时，第一式仍拉回为零，第二式改为 $-\sin x\,dx$。$\sin x$ 的零点彼此分离，所以改写后的表无法在任何非空开区间上通过完整性检验。

</div>

<div data-mb-solution="jet02-contact-change-answer" data-mb-for="jet02-contact-change">

**解答 2.2。** 对截面分量求导得 $v_y=e^u u_x/2$。在射流图中 $dv=e^u du$、$dy=2dx$，从而
$dv-v_y\,dy=e^u du-(e^u u_x/2)2dx=e^u(du-u_x\,dx)$。因 $e^u>0$，拉回后一侧为零当且仅当另一侧为零。

</div>

<div data-mb-solution="jet02-total-product-answer" data-mb-for="jet02-total-product">

**解答 2.3。** 总导数的三个贡献是 $\partial_xF=p^2$、$p\partial_uF=p$ 和 $q\partial_pF=2xpq$，故 $DF=p^2+p+2xpq$。在 $u=x^2$ 的二阶延长上，$p=2x$、$q=2$，代入给 $12x^2+2x$。直接在一阶延长上求值先得 $F=x(2x)^2+x^2=4x^3+x^2$，再求普通导数，仍得 $12x^2+2x$。

</div>

<div data-mb-solution="jet02-prolonged-product-answer" data-mb-for="jet02-prolonged-product">

**解答 2.4。** 根据乘积法则，

$$
 D_xF=u_{xx}u_y+u_xu_{xy}-1,\qquad
 D_yF=u_{xy}u_y+u_xu_{yy}.
$$

在原点令值和所有一阶、二阶坐标都为零，这确实是零函数的二阶射流。代入 $F$ 为零，但 $D_xF=-1$。若另有邻域上的光滑方程解具有这张表，对 $F=0$ 的恒等式沿 $x$ 求导便必须在该点给 $D_xF=0$，与表中数值矛盾。

</div>

<div data-mb-solution="jet02-gradient-compatibility-answer" data-mb-for="jet02-gradient-compatibility">

**解答 2.5。** 先算 $p_y=1=q_x$。取 $(a,b)=(0,0)$，积分得

$$
 u(x,y)=1+\int_0^x2s\,ds+\int_0^y(x-t)\,dt
       =1+x^2+xy-\tfrac12y^2 .
$$

两边的偏导分别为 $2x+y$、$x-y$，而原点的值为 $1$。若有两个这样的解，其差的两个偏导都是零。先沿一条水平线再沿一条竖线积分即可看出差在整个矩形上为原点处的值零，故解唯一。改用新的 $q$ 时，$q_x=1+2x$，和 $p_y=1$ 只在 $x=0$ 上相等。原点的任何开邻域都包含 $x\ne0$ 的点，因而不能在邻域上满足混合偏导交换所要求的相容条件。

</div>
