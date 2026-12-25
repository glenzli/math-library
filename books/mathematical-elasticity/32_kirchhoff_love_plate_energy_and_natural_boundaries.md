# 第三十二章　薄板不只是把许多梁并排摆放，边缘也会传递扭曲

把一条窄长的纸弯起来，梁模型已经能解释很多事；但手指去压一张有宽度的薄纸，沿两个方向的弯曲会耦合，边缘还可能把扭转传到角上。本章先从穿过厚度的线性应变分布得到经典薄板能量，再做两次分部积分，区分夹紧、简支与自由边。三种条件来自边缘允许怎样动，不是给同一个方程随意补两条限制。

## 32.1　厚度积分留下三次方，曲率之间仍有耦合

设平面区域为 $\Omega\subset\mathbb R^2$，板厚 $h$ 均匀，厚度坐标 $z\in[-h/2,h/2]$。中面小挠度为 $w(x,y)$。经典 Kirchhoff–Love 弯曲模型忽略中面伸长和领先阶横向剪切，取面内应变的弯曲部分为
$$
 \varepsilon_{\alpha\beta}(x,y,z)=-z\,\partial_{\alpha\beta}w(x,y),
 \qquad \alpha,\beta\in\{x,y\}.
$$
这来自面内位移 $-z\nabla w$：离中面同样远的两层，一边拉长、一边缩短。用[平面应力约化](09_plane_stress_and_schur_reduction.md)后的二维本构能量；并不是把三维应变的厚度正分量强制为零，同时又要求三维应力的厚度正分量为零。这里建立的是几何线性、小挠度弯曲模型；从三维非线性弹性取得薄板极限属于更强的结论，参见 [Friesecke、James 与 Müller](https://doi.org/10.1002/cpa.10048)。

设杨氏模量 $Y>0$、泊松比 $-1<\nu<1/2$。将二维能量密度
$Y[(1-\nu)|\varepsilon|^2+\nu(\operatorname{tr}\varepsilon)^2]/[2(1-\nu^2)]$ 沿厚度积分，用 $\int_{-h/2}^{h/2}z^2 dz=h^3/12$，得到
$$
 \mathcal E(w)=\frac D2\int_\Omega
    \big[(1-\nu)|\nabla^2w|^2+\nu(\Delta w)^2\big]\,dx\,dy,\qquad
 D=\frac{Yh^3}{12(1-\nu^2)} .
 \tag{32.1}
$$
矩阵模平方按 Frobenius 范数计算，所以 $|\nabla^2w|^2=w_{xx}^2+w_{yy}^2+2w_{xy}^2$。即使只沿 $x$ 方向有曲率，这个能量对 $y$ 方向曲率的导数也不一定为零；它包含泊松耦合，另外还有不能从两根独立梁得到的混合曲率项。

## 32.2　从弱式读出边缘还给了什么力

把单位中面面积上的横向载荷记为 $q$，总势能写成 $\mathcal E(w)-\int_\Omega q w$。定义能量对曲率矩阵的导数
$$
 \mathsf M=D\big[(1-\nu)\nabla^2w+\nu\Delta w\,I\big].
$$
此处直接用变分符号定义 $\mathsf M$，工程记号如取相反的弯矩正方向，就需同时改变对应边缘项的符号。

**命题 32.1（薄板方程与边缘做功）。** 对足够光滑的 $w,v$，在光滑边界上令 $n,t$ 为外法向与沿边单位切向，$\partial_s$ 为沿 $t$ 的弧长导数，则
$$
 \begin{aligned}
 \int_\Omega\mathsf M:\nabla^2 v
 &=\int_\Omega D\Delta^2 w\,v
   +\int_{\partial\Omega}\big(\mathsf M_{nn}\partial_n v-Q_n v\big)\,ds,\\
 Q_n&=(\operatorname{div}\mathsf M)\cdot n+\partial_s\mathsf M_{nt}.
 \end{aligned}
 \tag{32.2}
$$

**证明。** 对坐标先后做两次分部积分，内项为 $\operatorname{div}\operatorname{div}\mathsf M$。常系数下，它等于 $D[(1-\nu)\Delta^2w+\nu\Delta^2w]=D\Delta^2 w$。边界项先给 $(\mathsf M n)\cdot\nabla v-(\operatorname{div}\mathsf M)\cdot n\,v$。把第一部分分成 $\mathsf M_{nn}\partial_n v+\mathsf M_{nt}\partial_s v$，再沿每条光滑闭合边界积分，后一项变为 $-(\partial_s\mathsf M_{nt})v$，得到所写公式。$\square$

内点平衡式是 $D\Delta^2w=q$。在没有外加边缘作用时，夹紧边令 $w=\partial_n w=0$，两个试验迹都固定；简支边令 $w=0$，只剩自由的 $\partial_n v$，所以还需 $\mathsf M_{nn}=0$；光滑自由边两种试验迹都可选，故 $\mathsf M_{nn}=Q_n=0$。若边界分段光滑，沿单条边做切向分部积分还会有端点项，不能径自把光滑自由边的条件复制到每个角上。

## 32.3　固定边缘后，零能量的仿射位移被排除

**命题 32.2（夹紧板弱解）。** 对有界光滑区域及 $q\in L^2(\Omega)$，夹紧模型在 $H_0^2(\Omega)$ 上有唯一弱解，它也是总势能的唯一极小点。

**证明。** 对实对称二阶矩阵 $B$，分解为无迹部分和 $\tfrac12(\operatorname{tr}B)I$。能量二次型满足
$$
 (1-\nu)|B|^2+\nu(\operatorname{tr}B)^2
   =(1-\nu)|B_{\rm dev}|^2+\tfrac{1+\nu}{2}(\operatorname{tr}B)^2
   \ge \min(1-\nu,1+\nu)|B|^2 .
$$
在 $H_0^2$（紧支撑光滑函数的 $H^2$ 闭包）上，逐次使用 Poincaré 不等式，$L^2$ 与一阶导数范数都由 $\|\nabla^2w\|_{L^2}$ 控制。因此弱式左端的双线性型有界且强制，右端 $v\mapsto\int qv$ 有界，Lax–Milgram 定理给唯一解。总势能的差在弱解处只剩位移差的正二次型，故弱解就是唯一极小点。$\square$

自由板恰好提醒我们为什么需要边界条件：平移或整体线性倾斜都给零 Hessian。如果完全不加约束，载荷对这些位移做功，势能就可能沿某个零弯曲能方向降至负无穷。

## 习题

<div data-mb-exercise="ch32-ex01">

**32.1　只有一个方向弯，另一个方向能完全忽略吗。** 取 $w=\kappa x^2/2$。求弯曲能密度与 $\mathsf M_{xx},\mathsf M_{yy},\mathsf M_{xy}$，解释 $\nu\ne0$ 时没有 $y$ 曲率为何仍有 $y$ 弯矩。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2　沿两条坐标轴的曲率都为零，板还会弯吗。** 取 $w=\gamma xy$，求能量密度与弯矩矩阵，并给出 Hessian 的两个主曲率。

</div>

<div data-mb-exercise="ch32-ex03">

**32.3　圆边的简支条件不是照搬直边。** 对半径 $R$ 的圆板与径向挠度 $w=w(r)$，写明 $\mathsf M_{nn}=0$ 的条件，并将它与 $\Delta w(R)=0$ 比较。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4　全自由板的分布载荷要先满足哪些平衡。** 不加边缘作用，分别用试验函数 $1,x,y$ 写必要条件。再用总势能说明，若其中一个条件失败，就不是从众多解中随意选一个的问题。

</div>

<div data-mb-exercise="ch32-ex05">

**32.5　光滑边上的零条件为什么不够管住角。** 在矩形上用 $w=\gamma xy$、$\gamma\ne0$ 检查每条直边内部的 $\mathsf M_{nn}$ 与 $Q_n$，再直接算 $\int_\Omega \mathsf M:\nabla^2v$，写出所漏掉的角上取值。

</div>

[查看习题解答](SOLUTIONS.md#第三十二章)
