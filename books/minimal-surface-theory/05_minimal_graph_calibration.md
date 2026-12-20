# 第五章　极小图像的校准

把一圈铁丝弯在斜平面 $z=x$ 里，让它从正上方看恰好围成一个单位圆盘。用斜平面内的一块薄片封住铁丝，薄片的面积比它的投影大。若想把薄片压平来省面积，有些边缘点就得离开铁丝。那如果边缘钉住，只让圆盘内各点的高度自由改变，原来的斜片还会不会胜出？如果原来封住铁丝的不是平面，而是一张弯曲的极小图像呢？

一阶变分给出的是变形刚开始时的面积变化率，不能仅凭它比较相距很远的两张图像。我们可以换一种测量办法：找一个量，在原图像上恰好等于面积，在比较图像上不超过面积，而只要边界不动，它的总值就不变。这样，不必算出比较图像的面积，也能知道它不会更小。

## 5.1 面积元与向上法向

**定义 5.1（图像与同边界）。** 设 $\Omega\subset\mathbb R^2$ 是非空有界连通开集，边界为 $C^1$。记 $C^k(\overline\Omega)$ 为在 $\overline\Omega$ 上给定、能延拓为其某个开邻域上的 $C^k$ 函数的实值函数。对 $w\in C^2(\overline\Omega)$，它的图像是
$$
\Gamma_w=\{(x,y,w(x,y)):(x,y)\in\overline\Omega\}.
$$
同一底域上的两张图像 $\Gamma_u,\Gamma_v$ **同边界**，是指对每个 $p\in\partial\Omega$ 都有 $u(p)=v(p)$。

图像的每个边界点都能投影回平面边界上的唯一一点。因此，这里的边界条件就是要求两张图像的空间边界相同。底域可以有孔，此时不能只核对外面的一圈。

由第四章命题 4.8，图像参数 $X_w(x,y)=(x,y,w(x,y))$ 是单射浸入，面积密度是两切向量叉积的长度。保留叉积 $(-w_x,-w_y,1)$ 的方向，就同时获得了向上的单位法向。沿用图像面积 $\mathcal A(w)$，记面积元为 $dS$，则
$$
W_w=\sqrt{1+|\nabla w|^2},\qquad
\mathcal A(w)=\int_\Omega W_w\,dx\,dy,\qquad
dS=W_w\,dx\,dy,\qquad
\nu_w(x,y)=\frac{(-\nabla w,1)}{W_w}.
\tag{5.1}
$$
这里把 $\nu_w$ 写成平面点 $(x,y)$ 的函数，指的是图像上对应点的法向。计算通量时，单位法向的分母与面积密度正好抵消：$\nu_w\,dS=(-\nabla w,1)\,dx\,dy$。

**定义 5.2（极小图像）。** 对定义 5.1 中的底域 $\Omega$，设 $u\in C^2(\overline\Omega)$。若
$$
q_u=\frac{\nabla u}{W_u},\qquad
\operatorname{div}_{xy}q_u=0\quad\text{在 }\Omega\text{ 内},
\tag{5.2}
$$
就称 $\Gamma_u$ 为极小图像。这里 $\operatorname{div}_{xy}$ 是平面散度。

这里仍是第一章命题 1.4 所给的内部驻点方程：在 $\Omega$ 内用紧支集图像扰动，驻点当且仅当式 (5.2) 成立。第二章定理 2.4 已用严格凸性得出同边界最小性。本章换一种证明，把面积分成**可从边界计算的通量**与**由方向不合产生的非负差额**，并比较边界不完全相同的图像。

## 5.2 沿竖直线延拓单位法向

在曲面上给定一个单位向量场，可以把它与各点的向上单位法向做点积，再对面积积分。这个积分叫作向上的通量。点积最多为 $1$，所以通量不超过面积；场与法向处处一致时，通量就等于面积。但原图像的法向起初只定义在原图像上。要用它测量另一张图像，得先给不同高度上的点也指定方向。

**定义 5.3（本章所用的校准场）。** 对定义 5.1 中的 $\Omega$ 和 $u\in C^2(\overline\Omega)$，设三维向量场 $N$ 在 $\overline\Omega\times\mathbb R$ 的某个开邻域上是 $C^1$ 的。若在 $\Omega\times\mathbb R$ 内有 $|N|=1$、$\operatorname{div}_{xyz}N=0$，且对每个 $(x,y)\in\Omega$ 有 $N(x,y,u(x,y))=\nu_u(x,y)$，则称 $N$ 为 $\Gamma_u$ 的一个校准场。

**命题 5.4（竖直延拓）。** 设 $\Omega\subset\mathbb R^2$ 是非空有界连通开集，边界为 $C^1$。若 $u\in C^2(\overline\Omega)$ 满足极小图像方程 (5.2)，则
$$
N_u(x,y,z)=\nu_u(x,y)=\left(-q_u(x,y),\frac{1}{W_u(x,y)}\right)
\tag{5.3}
$$
是 $\Gamma_u$ 的一个校准场。

**证明。** 由于 $W_u\ge 1$，式 (5.3) 利用 $u$ 的 $C^2$ 延拓给出了一个在闭柱体的开邻域上为 $C^1$ 的场。由式 (5.1)，沿每条竖直线照搬的是同一个单位向量，而在 $\Gamma_u$ 上，它正是向上单位法向。散度的第三项只对高度 $z$ 求导，因此
$$
\operatorname{div}_{xyz}N_u
=-\operatorname{div}_{xy}q_u+\partial_z\!\left(\frac1{W_u}\right)
=-\operatorname{div}_{xy}q_u=0.
$$
最后一个等号用到了式 (5.2)。保持单位长度并不难；使这个延拓成为校准场的关键，是不随高度变化的选择恰好让散度归结为极小图像方程。

## 5.3 把通量差移到边界

两张图像可能相交，在底域的一些地方一张较高，在另一些地方另一张较高。因而不能总把它们分别当作一个立体的上盖和下盖。这里的场不随高度变化，可以把两次通量计算都移回同一张平面网格，不必先划分哪里在上、哪里在下。

**命题 5.5（通量的边界公式）。** 设 $\Omega\subset\mathbb R^2$ 是非空有界连通开集，边界为 $C^1$。设 $u,v\in C^2(\overline\Omega)$，且 $u$ 满足式 (5.2)。对 $w\in C^2(\overline\Omega)$，记
$$
\Phi_u(w)=\int_{\Gamma_w} N_u\cdot\nu_w\,dS,
$$
其中 $N_u$ 由式 (5.3) 给出。若 $n$ 是 $\partial\Omega$ 的平面外单位法向，$ds$ 是弧长元，则
$$
\Phi_u(v)-\Phi_u(u)=\int_{\partial\Omega}(v-u)\,q_u\cdot n\,ds.
\tag{5.4}
$$
特别地，若 $u=v$ 在整个 $\partial\Omega$ 上成立，则 $\Phi_u(v)=\Phi_u(u)$。

**证明。** 由式 (5.1) 的带方向面积元及式 (5.3) 的竖直延拓，
$$
\begin{aligned}
\Phi_u(w)
&=\int_\Omega N_u(x,y,w(x,y))\cdot(-\nabla w,1)\,dx\,dy\\
&=\int_\Omega\left(q_u\cdot\nabla w+\frac{1}{W_u}\right)\,dx\,dy.
\end{aligned}
$$
取 $w=v$ 与 $w=u$ 相减，和图像高度无关的那一项消掉，剩下 $\int_\Omega q_u\cdot\nabla(v-u)\,dx\,dy$。根据命题 5.4 中的散度计算，$\operatorname{div}_{xy}q_u=0$，故乘积法则给出
$$
q_u\cdot\nabla(v-u)=\operatorname{div}_{xy}\bigl((v-u)q_u\bigr).
$$
平面散度定理把有界 $C^1$ 域上一个 $C^1$ 向量场的散度积分换成它沿整个边界的外向通量。这里 $(v-u)q_u$ 在 $\overline\Omega$ 的某个开邻域上为 $C^1$，所以定理适用，得到式 (5.4)。若域有孔，积分也包括孔的边缘，那里的外法向指向孔内。

**定理 5.6（面积差中的边界项）。** 设 $\Omega\subset\mathbb R^2$ 是非空有界连通开集，边界为 $C^1$。设 $u,v\in C^2(\overline\Omega)$，$u$ 满足式 (5.2)，但不要求 $u,v$ 的边值一致。则
$$
\mathcal A(v)-\mathcal A(u)
=\int_{\partial\Omega}(v-u)\,q_u\cdot n\,ds
+\frac12\int_\Omega W_v\,|\nu_v-\nu_u|^2\,dx\,dy .
\tag{5.5}
$$
第二项非负，且为零当且仅当 $v-u$ 是常数。特别地，当边界积分为零时，$\mathcal A(v)\ge\mathcal A(u)$，等号当且仅当 $v$ 是 $u$ 的竖直平移；若还要求 $v=u$ 在整个边界上成立，则只能是 $v=u$。

**证明。** 在 $\Gamma_u$ 上，$N_u$ 与 $\nu_u$ 一致，所以 $\Phi_u(u)=\mathcal A(u)$。将面积差写成 $[\Phi_u(v)-\Phi_u(u)]+[\mathcal A(v)-\Phi_u(v)]$。前一项由命题 5.5 得到，后一项把面积元换回底面，得到
$$
\mathcal A(v)-\Phi_u(v)
=\int_\Omega W_v(1-\nu_u\cdot\nu_v)\,dx\,dy
=\frac12\int_\Omega W_v|\nu_v-\nu_u|^2\,dx\,dy.
$$
最后一步用两法向都是单位向量。第二项为零时，由被积函数连续非负且 $W_v\ge1$，在 $\Omega$ 内必有 $\nu_v=\nu_u$。比较式 (5.1) 的第三分量得 $W_v=W_u$，再比较其余分量得 $\nabla v=\nabla u$。$v-u$ 局部恒定，由底域连通性和边界连续性，它在 $\overline\Omega$ 上恒定。反过来，高度差恒定时梯度及法向相同。若边界还逐点同高，该常数为零，因为非空有界的开集有边界点。

边界固定时，式 (5.5) 的第一项消失，回到第二章练习 2.3 的法向差公式。边界不固定时，变化要分两部分看：法向偏离只能增加面积，边界项却可以增大也可以减小。整个论证只比较同一底域上的单值 $C^2$ 图像，并不构造任意给定边界的极小图像。

## 5.4 一块螺旋面与一个边界反例

斜平面的法向是常向量，测量通量就像沿固定方向取投影。图像弯曲时，校准场的方向可以随平面点而变。下面的例题既要算出这个方向，也要检查它的散度。

**例题 5.7（校准一块螺旋面）。** 设 $D=\{(x,y):(x-2)^2+y^2<1\}$，$a\in\mathbb R\setminus\{0\}$，令 $u(x,y)=a\arctan(y/x)$。求 $\Gamma_u$ 的竖直校准场，并对每个 $c\in\mathbb R$，比较 $\mathcal A(u)$ 与 $\mathcal A(v_c)$，其中
$$
v_c(x,y)=u(x,y)+c\bigl(1-(x-2)^2-y^2\bigr).
$$

**解。** $\overline D$ 上有 $x\ge 1$，所以 $u$ 在包含 $\overline D$ 的半平面 $x>0$ 上光滑。在这个半平面，取极角 $-\pi/2<\theta<\pi/2$，则 $z=a\theta$，故这是一块能写成单值图像的螺旋面。记 $r=\sqrt{x^2+y^2}$，直接求导得
$$
\nabla u=\frac{a}{r^2}(-y,x),\qquad
W_u=\frac{\sqrt{r^2+a^2}}{r},\qquad
q_u=g(r)(-y,x),\qquad
g(r)=\frac{a}{r\sqrt{r^2+a^2}}.
$$
由于 $\partial_x r=x/r$、$\partial_y r=y/r$，
$$
\operatorname{div}_{xy}q_u
=g'(r)\left(-y\frac{x}{r}+x\frac{y}{r}\right)=0.
$$
所以 $u$ 满足式 (5.2)，命题 5.4 给出的校准场为
$$
N_u(x,y,z)=\left(g(r)y,-g(r)x,\frac{r}{\sqrt{r^2+a^2}}\right).
$$
$D$ 的边界光滑，$u,v_c$ 都在 $\overline D$ 的邻域内光滑，且 $v_c-u$ 在 $\partial D$ 上为零。因此可以用定理 5.6。若 $c=0$，两张图像重合；若 $c\ne 0$，它们在圆心的高度相差 $c$、在边界相同，故不能只差常数，所以 $\mathcal A(v_c)>\mathcal A(u)$。

**反例 5.8（同一投影不能代替同一边界）。** 在单位圆盘 $D_0=\{(x,y):x^2+y^2<1\}$ 上，$u(x,y)=x$ 给出极小图像。但对每个 $0<t\le 1$，同一圆盘上的图像 $v_t(x,y)=(1-t)x$ 都满足 $\mathcal A(v_t)<\mathcal A(u)$。

**证明。** $q_u=(1,0)/\sqrt 2$ 是常向量，所以 $u$ 满足式 (5.2)。由式 (5.1)，
$$
\mathcal A(v_t)=\pi\sqrt{1+(1-t)^2}<\pi\sqrt 2=\mathcal A(u).
$$
无论 $t$ 多小，边界点 $(1,0)$ 处的高度都改变了。具体来说，单位圆上的平面外法向是 $(x,y)$，式 (5.4) 给出的通量差为
$$
-\frac{t}{\sqrt 2}\int_{\partial D_0}x^2\,ds
=-\frac{t\pi}{\sqrt 2}.
$$
最后一步用的是 $x=\cos\theta$、$ds=d\theta$。薄片压得更平，面积确实变小了；同时，原来固定边界所保住的通量也变小了。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1。** 在单位圆盘 $D=\{(x,y):x^2+y^2<1\}$ 上，令 $u=2x-y$，$v_t=u+t(1-x^2-y^2)$，其中 $t\in\mathbb R$。求 $u$ 的竖直校准场，直接积分求它穿过向上定向的 $\Gamma_{v_t}$ 的通量，并判断何时 $\mathcal A(v_t)=\mathcal A(u)$。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2。** 在单位圆盘 $D$ 上令 $u=0$。三维场 $M(x,y,z)=(\sin z,0,\cos z)$ 是单位场，且在 $\Gamma_u$ 上与向上法向一致。求 $\operatorname{div}_{xyz}M$。对 $0<t<\pi$，令 $v_t=t(1-x^2-y^2)$，计算 $M$ 穿过 $\Gamma_u$ 和 $\Gamma_{v_t}$ 的向上通量。这个计算说明，校准场的哪一条条件不能仅凭前两项性质推出？

</div>


<div data-mb-exercise="ch05-ex03">

**练习 5.3。** 设 $0<a<R_1<R_2$。记 $r=\sqrt{x^2+y^2}$，在环域 $\Omega=\{(x,y):R_1<r<R_2\}$ 上令
$$
u(x,y)=a\log\frac{r+\sqrt{r^2-a^2}}{a}.
$$
验证 $\Gamma_u$ 是极小图像，并证明它在同一环域上、两条边界圆的高度都固定的 $C^2$ 图像中唯一地使面积最小。若 $v\in C^2(\overline\Omega)$ 在外圈满足 $v=u$，在内圈满足 $v-u=c$，其中 $c\in\mathbb R$，计算 $\Phi_u(v)-\Phi_u(u)$。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4。** 在单位圆盘 $D$ 上取 $u(x,y)=x$。对任意在 $[-1,1]$ 的开邻域上为 $C^2$ 的实值函数 $h$，令 $v(x,y)=x+h(y)$。不必积分计算 $\mathcal A(v)$，证明即使边界不完全相同，仍有 $\Phi_u(v)=\Phi_u(u)$；再判断何时 $\mathcal A(v)=\mathcal A(u)$。

</div>
