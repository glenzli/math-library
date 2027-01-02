# 第十四章　横截结的自链绕数与 Legendrian 推开

上一章沿接触平面给 Legendrian 结做了一份不相交的副本，但没有要求副本仍切着接触平面。如果选定推开的方向，副本可以处处向同一侧穿过接触平面。对这样的横截结，接触平面不再含有切线，而是给出完整的法平面方向。我们将比较两种推开：一次把 Legendrian 结变为横截结，另一次在横截结旁做副本来算链绕。把中间两副标架放在一起，能看见为什么一个整数原样保留，另一个要带负号扣除。

## 14.1 法标架的绕数与链绕数

沿用[第十三章](13_legendrian_knot_framings_and_lagrangian_projection.md)的 $\alpha,\xi,X,Y,R,J$ 和空间定向。设 $\gamma$ 是任一有向光滑结，法向商丛
$$
\nu_\gamma=T\mathbb R^3|_\gamma/T\gamma
$$
的定向规定如下：若沿结的正切向与两个代表向量按此顺序构成环境正向，则两个法向商类是正向的。设 $(N_1,N_2)$ 是 $\nu_\gamma$ 的一副正向标架，可用管状坐标给其代表。任意非零法向场可写成 $V=aN_1+bN_2$。记 $d$ 为曲线 $(a,b)$ 相对零点的绕数。

**引理 14.1（换法向标架的链绕公式）。** 以小推开定义副本，有
$$
\operatorname{lk}(\gamma,\gamma_V)
=\operatorname{lk}(\gamma,\gamma_{N_1})+d .
\tag{14.1}
$$

**证明。** 在正向管状坐标 $S^1\times D^2$ 中，将 $V$ 的长度归一化后推向固定的细管壁。副本在管壁环面上的同调类等于一条纵线加 $d$ 条正向子午线：在原参数上它走一圈，沿圆形法向纤维正好走 $d$ 圈。纵线取常系数方向 $N_1$，就是 $\gamma_{N_1}$ 在管壁的代表。子午线以正向法盘为边界，法盘与 $\gamma$ 正交一次且交数为 $+1$：法盘的两个正向向量再接切向，与切向在前的定向差一个偶置换。链绕数关于结补中的闭链同调类可加，并且交换两个一维分量不变；后一事实可让两张跨链横截相交：其一维交链的边界，是第一张边界与第二张相交的点链，减去第一张与第二张边界相交的点链；取总系数为零，两种交数相等。于是子午线增加一次链绕，得到 (14.1)。

**定义 14.2（正横截结与自链绕数）。** 对有向光滑结 $\gamma$，若 $\alpha(\dot\gamma)>0$ 处处成立，称它为**正横截结**。其自链绕数 $\operatorname{sl}(\gamma)$ 定义为用全局接触平面场中的向量 $X$ 沿结推开得到的链绕数。因为 $\xi$ 与正切线横截，$X$ 在法商里永不为零；且 $\xi\to\nu_\gamma$ 保定向，因为对 $\xi$ 的正基 $(X,Y)$，$\alpha\wedge d\alpha(\dot\gamma,X,Y)=\alpha(\dot\gamma)>0$。

改用任一处处不为零的全局接触平面场，结果相同：它在全局标架 $(X,Y)$ 中的方向是从可缩空间 $\mathbb R^3$ 到单位圆的映射，沿结的绕数为零。更一般地，可以改用延伸到一张单边界 Seifert 曲面的无零接触截面；其相对 $(X,Y)$ 的方向在曲面边界的绕数为零，因为该边界在曲面的一次同调中为零。如果仅在结上任选截面而不要求能延伸，则未必给同样的 $\operatorname{sl}$。在一族正横截结中，推开方向一直横截切线，可在紧的参数带内统一取小距离，链绕数保持不变。

## 14.2 Legendrian 结的正横截推开

设 $\gamma$ 是一条有向 Legendrian 结，$T=\dot\gamma$，$V=JT$。沿结将 $V$ 延拓为邻域中的接触平面场 $\widetilde V$：在管状坐标内将它在 $(X,Y)$ 中的两个系数平滑延拓即可。记 $\phi_\varepsilon$ 为 $-\widetilde V$ 的时间 $\varepsilon$ 流，取
$$
\gamma_\varepsilon^+=\phi_\varepsilon\circ\gamma .
$$
对很小的 $\varepsilon>0$，这就是从 $-V$ 一侧推开的候选。符号要从接触形式验证，而不是从图上猜测。由 Cartan 公式和 $\alpha(\widetilde V)=0$，
$$
\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0}
\alpha(\dot\gamma_\varepsilon^+)
=(\mathcal L_{-\widetilde V}\alpha)(T)
=d\alpha(T,V)=\|T\|_\xi^2>0 .
\tag{14.2}
$$
在 $\varepsilon=0$，接触形式取值是零。切向模的平方在参数圆上有正的最小值，因此对统一的充分小 $\varepsilon>0$，推开的整条结都正横截。若向相反方向推却保留原参数方向，所得结处处负横截。

这一定义所得的正横截同位类不依赖所选延拓。给两种沿原结取值均为 $V$ 的延拓，在公共邻域取其线性插值，仍在 $\xi$ 中，且式 (14.2) 的导数不变。沿紧的插值参数区间选择统一足够小的正时间，便得到正横截同位；再沿各流改变足够小的正时间只在同一族结内移动。以下记任一充分小的代表为 $T_+(\gamma)$，这里的 $T_+$ 表示一条结，而 $T$ 在上式表示原切向。

## 14.3 正横截推开的自链绕公式

**定理 14.3（正横截推开的自链绕）。** 在上述符号约定下，
$$
\operatorname{sl}(T_+(\gamma))=\operatorname{tb}(\gamma)-\operatorname{rot}(\gamma).
\tag{14.3}
$$

**证明。** 写 $\tau_\varepsilon=\dot\gamma_\varepsilon^+$、$b_\varepsilon=\alpha(\tau_\varepsilon)$。对小的正 $\varepsilon$，$b_\varepsilon>0$。令
$$
c_\varepsilon=\|\tau_\varepsilon-b_\varepsilon R\|_\xi,\qquad
U_\varepsilon=(\tau_\varepsilon-b_\varepsilon R)/c_\varepsilon,\qquad
V_\varepsilon=J U_\varepsilon .
$$
$U_\varepsilon$ 在 $\varepsilon=0$ 时是 $T/\|T\|_\xi$，故在充分小的参数带内 $c_\varepsilon>0$。在 $\nu_{\gamma_\varepsilon^+}$ 中，$([V_\varepsilon],[R])$ 是正向标架：$(\tau_\varepsilon,V_\varepsilon,R)$ 的定向与 $(U_\varepsilon,V_\varepsilon,R)$ 相同，因第一列去掉 $b_\varepsilon R$ 后只差一个正尺度。到 $\varepsilon=0$，第一根回到 $V$ 的正归一化，所以沿第一根推开的链绕数对小 $\varepsilon$ 仍是 $\operatorname{tb}(\gamma)$，由整族不交的管状副本作同伦可见。

现在用于 $\operatorname{sl}$ 的方向是 $X$。在接触标架 $(U_\varepsilon,V_\varepsilon)$ 中，$X$ 的方向绕数是 $U_\varepsilon$ 在 $(X,Y)$ 中绕数的负值：若 $U_\varepsilon=(\cos\theta)X+(\sin\theta)Y$，则 $X=(\cos\theta)U_\varepsilon-(\sin\theta)V_\varepsilon$。$U_\varepsilon$ 沿参数带同伦到归一化的 $T$，所以该绕数等于 $-\operatorname{rot}(\gamma)$。

投到法商以后有 $[U_\varepsilon]=-(b_\varepsilon/c_\varepsilon)[R]$。因此从接触基 $(U_\varepsilon,V_\varepsilon)$ 向法标架 $([V_\varepsilon],[R])$ 表示同一向量，坐标变化是
$$
\begin{pmatrix}0&1\\-b_\varepsilon/c_\varepsilon&0\end{pmatrix}.
$$
正比值 $b_\varepsilon/c_\varepsilon$ 可连续变到 $1$；矩阵始终可逆，最后只是一个固定旋转，不改变方向绕数。故 $[X]$ 相对于计算 $\operatorname{tb}$ 的法标架绕了 $-\operatorname{rot}(\gamma)$ 圈。代入引理 14.1，得到 (14.3)。这与 [Etnyre 综述 §2.9](https://etnyre.math.gatech.edu/preprints/papers/legsur.pdf#page=18)的正向推开公式一致。

若保留同一条无向 Legendrian 曲线而把其方向反过来，记为 $-\gamma$。这也反转了 $T,V$；因此 $T_+(-\gamma)$ 是原来向 $+V$ 推开的负横截结，再改变方向使它为正。旋转数反号，$\operatorname{tb}$ 不变，所以 $\operatorname{sl}(T_+(-\gamma))=\operatorname{tb}(\gamma)+\operatorname{rot}(\gamma)$。这说明不能只说「从两个方向任选一边」，而不交代取向。

**例 14.4（直接给平面圆算自链绕）。** 令 $\zeta=z-\tfrac12xy$，于是
$$
\alpha=d\zeta+\tfrac12(x\,dy-y\,dx),\qquad
X=\partial_x+\tfrac12 y\,\partial_\zeta .
$$
取半径 $r>0$ 的平面圆 $(x,y,\zeta)=(r\cos t,r\sin t,0)$，其 $\alpha$ 在正切向上的值是 $r^2/2>0$。以 $e_r,e_\theta$ 表示平面径向、角向单位向量，法商正标架可取 $([-e_r],[\partial_\zeta])$。第一根推到同平面的内侧同心圆，链绕数为零：可用原圆上方的半球作跨链，与内圆不交。在该标架中 $X$ 的法向系数是 $(-\cos t,\tfrac r2\sin t)$，绕数为 $-1$。按 (14.1)，$\operatorname{sl}=-1$。这是不通过 Legendrian 推开求出的同一个常见整数；而同位不变量相等本身并不判定两条横截结同位。

## 习题

<div data-mb-exercise="ch14-ex01">

**练习 14.1（用转动的法场推平面圆）。** 对例 14.4 的圆和法标架 $([-e_r],[\partial_\zeta])$，以 $V_k=\cos(kt)(-e_r)+\sin(kt)\partial_\zeta$ 推开，其中 $k\in\mathbb Z$。求所得链绕数，并判断它是否必是自链绕数。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2（起伏多大时仍是正横截）。** 在例 14.4 的坐标中，改取 $(r\cos t,r\sin t,A\sin(nt))$，其中 $n\ge1$ 为整数。求对它为正横截结的充要条件。在满足条件时求自链绕数。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3（八字投影的两种推开）。** 对第十三章例 13.3 的 Legendrian 结，求 $T_+(\gamma)$ 与 $T_+(-\gamma)$ 的自链绕数。直接求式 (14.2) 在该例中的一阶系数，说明整条曲线上的正性不是只在双点附近才成立。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4（为何不能任取一根圈上接触截面）。** 设 $\gamma$ 是正横截结，沿它取 $W_k(t)=\cos(kt)X+\sin(kt)Y$，$k$ 为整数。求该场推开的链绕数与 $\operatorname{sl}(\gamma)$ 的差；说明哪些 $k$ 的场能作为一份无零接触截面延伸到一张定向 Seifert 曲面上。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5（同一个接触链绕数，不同的旋转数）。** 假设两条有向 Legendrian 结的 $\operatorname{tb}$ 相同，但 $\operatorname{rot}$ 不同。判断它们各自的正横截推开能否正横截同位。若同时反转两条 Legendrian 结的方向，两个自链绕数的差如何变化？若两个自链绕数恰好相等，在本章的论证中能否反推同位？

</div>

[查看本章题解](SOLUTIONS.md#第十四章)
