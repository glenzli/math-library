# 第二十三章　整仿射坐标的转换与环面 monodromy

一张作用角坐标表要选定周期格的一组整数基。走到邻近坐标域时，新整数基不能随位置连续地做任意实数旋转，只能用固定的整系数换基。在一条闭路上，如果每段都把基顺畅地传给下一段，回到出发点却可能得到一组不同的基。我们先写清作用和角各用哪个矩阵，再造一个没有奇异纤维的剪切商，直接看见这个绕行现象；最后用另一个例子说明，即使整格基能够全局选定，作用一形式也未必有全局的实值原函数。

## 23.1　作用坐标换基，角必须作逆转置

对正则 Lagrange 环面纤维化 $\pi:M\to B$，假设每个点都有[上一章](22_liouville_arnold_action_angle_from_period_lattices.md)形式的作用角坐标。这里底空间 $B$ 不要求整体是 $\mathbb R^n$ 的开集；每个局部下沉坐标已足以应用那一章。

**命题 23.1（作用角过渡）。** 在两个作用角图的连通底交集上，作用坐标的过渡为 $I'=AI+c$，其中 $A\in\operatorname{GL}(n,\mathbb Z)$、$c\in\mathbb R^n$ 都是常量。角坐标的过渡必为
$$
\theta'=A^{-\mathsf T}\theta+\gamma(I)\pmod{\mathbb Z^n}.
$$
局部取 $\gamma$ 的实值提升时，它还满足 $\sum_j\gamma_j\,dI'_j$ 是闭一形式。

**证明。** 在一个作用角图里，由底函数的拉回产生的竖直哈密顿流，只有在其底微分具有整数系数时，才在该纤维上时间一返回。准确说，底协向量的周期格就是 $\sum_j \mathbb Z\,dI_j$：协向量 $\sum_j m_jdI_j$ 所给的哈密顿场就是 $\sum_jm_j\partial_{\theta_j}$，时间一是否返回恰看 $m$ 是否在 $\mathbb Z^n$ 中。因此两组 $dI_i$、$dI'_i$ 都是同一个周期协向量格的基。换基矩阵逐点落在 $\operatorname{GL}(n,\mathbb Z)$，同时随底点光滑，故在连通交集上为常量 $A$；积分得 $I'=AI+c$。按本书的正号约定，$X_{I'_j}=\sum_i A_{ji}\partial_{\theta_i}$。新角坐标中它是 $\partial_{\theta'_j}$，所以角坐标关于竖直方向的导数矩阵为 $A^{-\mathsf T}$。在相连的环面上，从 $\theta'$ 减去由 $A^{-\mathsf T}$ 诱导的圆值线性角，余项的竖直导数为零，故余项只依赖底点。

再将 $d\theta'=A^{-\mathsf T}\,d\theta+d\gamma$、$dI'=A\,dI$ 代入辛形式。线性部分因互为逆转置而保留 $\sum_i d\theta_i\wedge dI_i$，额外底项是 $\sum_j d\gamma_j\wedge dI'_j=d(\sum_j\gamma_jdI'_j)$。两个坐标图均为标准形，所以该项为零。不同实值提升局部只差整数常向量，不影响闭性。$\square$

因此作用图在底空间上建立了一个**整仿射结构**：仿射过渡的线性部分是整数可逆矩阵。周期格作为协向量格可沿底空间的路径用这些局部基连续传递，绕闭路后得到出发格的一个自同构，称为此闭路的 **monodromy**。在纤维中用时间一闭轨代表整数周期，就等同于纤维 $H_1(\mathbb T^n;\mathbb Z)$ 的绕行作用。固定一个初始基才能写矩阵，改变初始基只把所得矩阵共轭。若有全局作用角坐标，它提供全局周期基，每条闭路的这个作用必为恒等。

## 23.2　一份显式的剪切商

取开半平面 $\widetilde B=\{(x,y)\in\mathbb R^2:y>0\}$ 和矩阵
$$
A=\begin{pmatrix}1&1\\0&1\end{pmatrix}.
$$
底变换 $T(x,y)=(x+y,y)$ 在坐标 $(u,y)=(x/y,y)$ 中化为 $(u+1,y)$，故整数迭代自由且恰当不连续，商 $B$ 是 $\mathbb R/\mathbb Z\times(0,\infty)$。在 $\widetilde B\times\mathbb T^2$ 取辛形式
$$
\widetilde\omega=d\theta_1\wedge dx+d\theta_2\wedge dy.
$$
用 $(b,\theta)\mapsto(Ab,A^{-\mathsf T}\theta)$ 提升底变换。因为 $A^{-\mathsf T}$ 是整数矩阵，角变换在环面上良定义；直接代入可知它保持 $\widetilde\omega$。作用在总空间上仍自由且恰当不连续，由底上的同样性质保证，所以总空间商是光滑辛流形，投影到 $B$ 的每条纤维都是无奇点的 Lagrange 二维环面。对底的小开集取一支提升即可看见局部作用角坐标。

**命题 23.2（剪切商的绕行）。** 沿 $u$ 从零增到一、保持 $y=y_0>0$ 的闭路，若在初始纤维用普通角圈编基，则纤维一阶整数同调的 monodromy 是
$$
A^{\mathsf T}=\begin{pmatrix}1&0\\1&1\end{pmatrix}.
$$

**证明。** 把底路径提升为从 $(0,y_0)$ 到 $(y_0,y_0)=A(0,y_0)$，并在乘积中把纤维的角圈保持不动。到终点后，要和出发纤维比较，须用提升变换的逆将它送回出发点；其在角圈上的作用是 $(A^{-\mathsf T})^{-1}=A^{\mathsf T}$。因此第一角圈回到第一、第二角圈之和，第二角圈保持不变。若选择反方向的闭路，得到逆矩阵。$\square$

零角 $\theta=0$ 在所有这些变换下保持，故给一个全局的 Lagrange 截面。虽然有这个全局原点，却没有全局作用角坐标，因为 monodromy 非平凡。这说明选好每条纤维的原点，与把每条纤维的整数方向统一排成基，是两个不同的任务。

## 23.3　无绕行也不等于存在全局实作用

再取 $(\mathbb R/\mathbb Z)_q\times(\mathbb R/\mathbb Z)_\theta$，用 $\omega=d\theta\wedge dq$，投影到底圆 $q$。它有全局周期基 $dq$，所以 monodromy 为恒等；但 $\int_{\mathbb R/\mathbb Z}dq=1$，故 $dq$ 不是某个全局实函数的微分。秩一格的其他全局基只能是 $-dq$，它也不正合。因此没有全局实值作用坐标。可以在每一小段上取实值提升 $I=q$；走完整个圆时，这个提升加了一，而没有改变微分。这个障碍落在整仿射过渡的平移部分，在量上和上节的剪切区别开来。

两例分别检验全局作用角问题的不同必要条件：有一组全局周期基，且基中的闭一形式要有全局原函数。由这里没有再推导一般纤维化存在全局坐标的充分条件；关于还需记录的全局信息，可读 [Duistermaat, *On global action-angle coordinates*](https://onlinelibrary.wiley.com/doi/10.1002/cpa.3160330602)。

## 习题

<div data-mb-exercise="ch23-ex01">

**练习 23.1。** 在二维作用角图上取 $I'_1=I_1+2I_2$、$I'_2=I_2$。计算不加角平移时对应的两个新角，并直接验证辛形式不变。

</div>

<div data-mb-exercise="ch23-ex02">

**练习 23.2。** 固定作用坐标 $I$，分别用 $\gamma(I)=(I_2,I_1)$ 和 $\gamma(I)=(I_2,0)$ 来平移二维角坐标，判断哪些是辛变换，并写出出现的底二形式。

</div>

<div data-mb-exercise="ch23-ex03">

**练习 23.3。** 在剪切商模型中，把 $A$ 改为 $\begin{pmatrix}1&k\\0&1\end{pmatrix}$，其中 $k$ 是非零整数，令底圈坐标为 $u=x/(ky)$ 模一。沿此坐标正向绕 $m$ 圈（$m\in\mathbb Z$ 可为负），求对纤维同调列向量的作用，并求被一次正绕行固定的整格。

</div>

<div data-mb-exercise="ch23-ex04">

**练习 23.4。** 令底圆周长为 $L>0$、纤维角仍取周期一，在 $(\mathbb R/L\mathbb Z)_q\times(\mathbb R/\mathbb Z)_\theta$ 上取 $\omega=d\theta\wedge dq$。求周期格基及作用坐标沿整圈的平移量。是否可以直接把 $dq$ 除以 $L$，得到不受此障碍的作用坐标？

</div>

<div data-mb-exercise="ch23-ex05">

**练习 23.5。** 若二维作用角图中的哈密顿函数为 $h(I)=I_1^2/2+2I_2$，求其流。分别判定 $I_1=3$ 与 $I_1=\sqrt2$ 的环面上的轨道是否闭合，并在闭合时求最小正周期。

</div>

[查看本章习题解答](SOLUTIONS.md#第二十三章)
