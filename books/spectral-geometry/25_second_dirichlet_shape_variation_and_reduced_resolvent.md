# 第二十五章　一阶都没变，振膜为什么仍能在二阶变调

把圆膜沿切线挪动，边界在一阶似乎没有向外或向内走。这个动作可以来自真正的转动，也可以来自一条直线近似的转动路径：前者不会改变频率，后者却在二阶让圆悄悄变大。即使变形路径完全给定，单看旧振型上的二阶能量也还不够，因为振型本身会向别的模式偏转。下面用一次投影把这两种来源拆开，并给出可算的修正项。

## 25.1 拉回到固定域，并给旧振型保留同一投影

设 $\Omega$ 是有界光滑区域，$F_t:\overline\Omega\to\overline{\Omega_t}$ 是一族小参数微分同胚，$F_0=\mathrm{id}$，关于 $t$ 在 $C^1(\overline\Omega)$ 范数下实解析。写 $D_t=DF_t$、$j_t=\det D_t>0$。拉回到固定的 $H_0^1(\Omega)$，两个实对称型为
$$
 a_t(f,g)=\int_\Omega\nabla f\cdot D_t^{-1}D_t^{-{\mathsf T}}\nabla g\,j_t,\qquad
 b_t(f,g)=\int_\Omega fg\,j_t.
 \tag{25.1}
$$
按幂次写 $a_t=a_0+ta_1+t^2a_2+O(t^3)$，$b_t$ 用同样记法。这里 $a_2,b_2$ 是二阶系数，即相应二阶导数的一半。在接下来的证明中，除域变形外也可允许任何有同样解析性、$a_t$ 一致强制且 $b_t$ 为正紧型的对称双线性问题；这让固定域上的势扰动也能使用同一套公式。

用 $a_0$ 为 Hilbert 内积，把两个型表示为算子 $\mathcal A_t,\mathcal B_t$。由于 $\mathcal A_0=I$，正算子 $\mathcal A_t^{-1/2}$ 的二项级数在零点附近收敛。广义问题的特征值倒数是紧自伴族 $K_t=\mathcal A_t^{-1/2}\mathcal B_t\mathcal A_t^{-1/2}$ 的非零特征值。围绕旧非零特征值用预解积分得到解析谱投影，秩不变；这些是[闭流形紧预解构造](11_compact_manifold_resolvent_and_laplace_spectrum.md)中紧性思想在固定域扰动上的用法。对简单根，投影到新特征直线后变回广义问题，并令 $b_0(u(t),u)=1$，其中 $u$ 是 $b_0$ 归一的旧特征函数。这个归一使一阶修正 $w=u'(0)$ 自动满足 $b_0(w,u)=0$。

## 25.2 直接二阶项要减去经别的模态返回的量

设 $\lambda_k=\lambda$ 是简单旧特征值，$u=u_k$，旧谱具有 $b_0$ 正交归一基 $u_\ell$。定义 $Q_i=a_i-\lambda b_i$（$i=1,2$）。

**定理 25.1（简单根的二阶预解公式）。** 设 $\lambda(t)=\lambda+t\ell+t^2c+O(t^3)$，则
$$
 \ell=Q_1(u,u),\qquad
 c=Q_2(u,u)-\ell b_1(u,u)
       -\sum_{j\ne k}
          \frac{|Q_1(u,u_{j})|^2}{\lambda_{j}-\lambda}.
 \tag{25.2}
$$
和式遍历除目标模态外的所有旧模态。

**证明。** 用 $\dot u=w$ 将方程的一阶项写为
$$
 (a_0-\lambda b_0)(w,v)=-Q_1(u,v)+\ell b_0(u,v).
$$
对 $v=u$ 得 $\ell$；对别的模态 $v=u_j$ 得 $b_0(w,u_j)=-Q_1(u,u_j)/(\lambda_j-\lambda)$。这一步在旧模态正交补上求逆，也叫约化预解。再抽取原方程的二次项，取 $v=u$；出现的 $t^2$ 振型系数被 $a_0-\lambda b_0$ 消掉，剩下
$$
 c=Q_2(u,u)-\ell b_1(u,u)+Q_1(w,u).
$$
把 $w$ 的谱系数代入即得 (25.2)。级数是绝对收敛的：$Q_1(u,\cdot)$ 在 $a_0$ 范数下连续，$\{u_j/\sqrt{\lambda_j}\}$ 是该内积中的正交归一基，所以 $\sum_j |Q_1(u,u_j)|^2/\lambda_j<\infty$；高频时 $\lambda_j-\lambda$ 与 $\lambda_j$ 可比，低频只有有限项而且已排除目标根。$\square$

特别地，固定质量 $b_t=b_0$、刚度仅增添线性项 $a_t=a_0+ta_1$ 时，若看最低简单特征值，所有分母均正，故二阶系数非正。若看中间的特征值，低模态给正的修正、高模态给负的修正，不能从“一阶斜率为零”推出二阶项的符号。

## 25.3 一阶方向相同，也要说明二阶是怎么走的

若 $F_t=x+tV(x)$，记 $L=DV$，并记
$$
 j_1=\operatorname{tr}L,\qquad
 j_2=\frac{(\operatorname{tr}L)^2-\operatorname{tr}(L^2)}2 .
$$
将 (25.1) 中的矩阵和行列式展开，得到
$$
 \begin{aligned}
 b_1(f,g)&=\int_\Omega j_1fg,& b_2(f,g)&=\int_\Omega j_2fg,\\
 D_t^{-1}D_t^{-{\mathsf T}}j_t
  &= I+t[j_1I-(L+L^{\mathsf T})]\\
  &\quad+t^2[j_2I-j_1(L+L^{\mathsf T})+L^2+LL^{\mathsf T}+(L^{\mathsf T})^2]
       +O(t^3).
 \end{aligned}
 \tag{25.3}
$$
若真实路径多了 $\tfrac12 t^2W(x)$，则 $a_2,b_2$ 另外加上沿 $W$ 的一阶型系数的一半，而 $a_1,b_1$ 不变。故两条路径的 $\lambda''(0)$ 之差，就是以 $W$ 为速度的一阶导数。对 Dirichlet 问题，后者可再写成 Hadamard 边界积分 $-\int_{\partial\Omega}(W\cdot n)(\partial_nu)^2\,\mathrm dS$；它来自 $Q_1(u,u)$ 积分分部，见 [Grinfeld 的一、二阶域变分论文](https://doi.org/10.1007/s10957-010-9681-6)。

例如平面中令 $J(x,y)=(-y,x)$。真正的旋转 $F_t=e^{tJ}$ 不动谱；直线近似 $F_t=I+tJ$ 却有 $(I+tJ)^{\mathsf T}(I+tJ)=(1+t^2)I$，是旋转加比例 $\sqrt{1+t^2}$ 的伸缩，由[精确伸缩律](06_spectral_scaling_on_domains.md)给 $\lambda(t)=(1+t^2)^{-1}\lambda$。两个一阶速度都是 $Jx$，但各自的 $\lambda''(0)$ 为 $0$ 与 $-2\lambda$。把方向速度相同误当成二阶变形也相同，就会丢掉这项差异。[下一章](26_degenerate_second_order_spectral_splitting.md)把约化预解放到重特征值上。

## 习题

<div data-mb-exercise="ch25-ex01">

**25.1　精确伸缩复核二阶系数。** 对 $F_t=(1+t)I$，求 $a_1,a_2,b_1,b_2$，证明模态混合项全为零，再用 (25.2) 得到二阶系数。

</div>

<div data-mb-exercise="ch25-ex02">

**25.2　换成随域归一会改变哪个振型系数。** 一阶推导用了 $b_0(u(t),u)=1$。若改为 $b_t(u(t),u(t))=1$，求新 $w$ 的 $u$ 分量；用二阶方程说明最后的 $c$ 不变。

</div>

<div data-mb-exercise="ch25-ex03">

**25.3　相对于切向近似，真正旋转补回了多少。** 对 $F_t=I+tJ$ 与 $F_t=e^{tJ}$，找出加速度之差 $W$，再从它的一阶形状导数算出两条路径 $\lambda''(0)$ 的差，不直接用直线路径的精确谱。

</div>

<div data-mb-exercise="ch25-ex04">

**25.4　固定位势的基态曲率何时为零。** 在有界连通域的 Dirichlet Laplace 刚度上加 $ta_1$，其中 $a_1(f,g)=\int Wfg$、$W$ 为有界实函数，质量不变。证明简单基态满足 $\lambda_1''(0)\le0$，且等号恰在 $W$ 几乎处处为常数时成立。

</div>

<div data-mb-exercise="ch25-ex05">

**25.5　中间模态能被低模态推上去。** 在线性刚度 $A(t)=\operatorname{diag}(1,2,4)+tM$、质量为恒等的模型中，令 $M_{12}=M_{21}=a$、$M_{23}=M_{32}=b$，其他项为零。求旧值 $2$ 的二阶系数，给出一组正、一组负及一组零的例子。

</div>
