# 第五十三章　把 Minkowski 时空的无穷远画到有限圆柱上，它的因果边界是什么

前几章讨论了 de Sitter 的共形边界以及共形缩放时零测地线形状不变的原因。本章以最基本的四维 Minkowski 时空为例，利用双零坐标的反正切变换，把无限的时间和半径放入有限的 Einstein 圆柱坐标域。我们精确推导共形因子、图区范围与几类无穷远各自的位置，并用上一章的共形标量算子在这个坐标中处理球对称自由波。这不是把无穷远强行视为原物理度量内的普通点，而是把原时空作为光滑延拓圆柱中的一个共形开域来研究。

## 53.1　从双零坐标到具有有限坐标的共形空间

四维平直 Minkowski 度量采用球坐标，
$$
 g=-dt^2+dr^2+r^2d\Omega_2^2,\quad
 -\infty<t<\infty,\quad 0\le r<\infty,
$$
其中 $d\Omega_2^2$ 是单位二球面的标准度量。半径零处球坐标退化，但原 Cartesian 度量光滑。定义双零坐标 $u=t-r$、$v=t+r$（本章不再用 $u$ 表示对数共形因子），于是
$$
 g=-du\,dv+\frac{(v-u)^2}{4}d\Omega_2^2,\qquad u\le v .
 \tag{53.1}
$$
令 $U=\arctan u,\ V=\arctan v$，均在 $(-\pi/2,\pi/2)$ 内，再令
$$
 T=U+V,\qquad R=V-U .
 \tag{53.2}
$$
因为 $U\le V$，故 $R\ge0$。

**定理 53.1（Minkowski 的共形圆柱嵌入）。** 定义
$$
 \Omega=2\cos U\cos V=\cos T+\cos R>0
$$
于上述图区，则
$$
 \widehat g=\Omega^2g=-dT^2+dR^2+\sin^2R\,d\Omega_2^2,\qquad
 0\le R<\pi,\quad |T|+R<\pi.
 \tag{53.3}
$$
右侧是 Einstein 静态圆柱 $\mathbb R\times S^3$ 的度量在该图区的限制；$R$ 是单位三球面相对于一极点的测地极坐标。

**证明。** 因 $du=\sec^2U\,dU,\ dv=\sec^2V\,dV$，$\Omega^2(-du\,dv)=-4dU\,dV=-dT^2+dR^2$。此外
$r=(\tan V-\tan U)/2=\sin(V-U)/(2\cos U\cos V)$，故 $\Omega r=\sin R$，得到空间角度项。范围来自 $-\pi/2<U=(T-R)/2$ 和 $V=(T+R)/2<\pi/2$，即 $R\ge0$、$R-T<\pi$、$T+R<\pi$，合并为上述菱形域不等式。反过来该不等式保证 $U,V$ 的取值及顺序正确。$\Omega>0$ 于内部且右侧几何在 $R=0,\pi$ 的空间极点可用三球面正则坐标延拓，证毕。

利用显式逆变换，还可写
$$
 t=\frac{\sin T}{\cos T+\cos R},\qquad
 r=\frac{\sin R}{\cos T+\cos R}.
 \tag{53.4}
$$
$\widehat g$ 在更大的圆柱上光滑，而 $g=\Omega^{-2}\widehat g$ 在 $\Omega=0$ 处具有比例因子的奇性。这是共形延拓，不是原物理时空跨过这些点的等距延拓。

## 53.2　未来、过去的零无穷远与三个顶点

在 $(T,R)$ 的径向图中，度量 $\widehat g$ 的径向零线仍满足 $dT=\pm dR$，所以两族径向零测地线的无参数轨迹是 $T-R$ 或 $T+R$ 为常数的线。由第五十章共形保持零测地线形状的结果，它们也表示原 Minkowski 的相应无参数轨迹。

闭图区的 $\Omega=0$ 表面分成如下几部分：

- 未来零无穷远 $\mathscr I^+$：$T+R=\pi$ 且 $0<R<\pi$，对应 $V\to\pi/2$、$U$ 在内部有限；
- 过去零无穷远 $\mathscr I^-$：$T-R=-\pi$ 且 $0<R<\pi$，对应 $U\to-\pi/2$、$V$ 在内部有限；
- 未来类时无穷远 $i^+$：$(T,R)=(\pi,0)$；过去类时无穷远 $i^-$：$(T,R)=(-\pi,0)$；
- 空间无穷远 $i^0$：$(T,R)=(0,\pi)$。

在 $R=0$ 或 $\pi$ 处，角方向缩并成三球面的相应极点。如此列出的无穷远，是 Minkowski 域在这个指定共形延拓中的边界部分，不是在原度量下增添了可有限固有时访问的新点。

**命题 53.2（边界光滑部分的零性）。** 在 $\mathscr I^\pm$ 的内部，$\Omega=0$ 且 $d\Omega\ne0$，其相对于 $\widehat g$ 的法向量为零向量方向，即两部分都是零超曲面；在三个顶点 $i^\pm,i^0$，$d\Omega=0$。

**证明。** $d\Omega=-\sin T\,dT-\sin R\,dR$，所以
$|d\Omega|_{\widehat g}^2=-\sin^2T+\sin^2R$。在 $\mathscr I^+$，$T=\pi-R$，$\sin T=\sin R$；在 $\mathscr I^-$，$T=R-\pi$，$\sin T=-\sin R$，两者平方均相等。且 $0<R<\pi$ 给 $\sin R>0$，从而 $d\Omega\ne0$。在三个顶点，两个正弦均零，所以微分消失（空间极点可由正则坐标连续延拓）。证毕。

例如固定 $u$ 的未来向外径向零线，当 $v\to+\infty$ 时 $V\to\pi/2$、$U$ 有限，落在 $\mathscr I^+$ 内部。固定 $v$ 向过去的射线同理落在 $\mathscr I^-$。固定 $r$ 且 $t\to+\infty$ 时两个双零坐标均趋正无穷，故终点是 $i^+$；更一般的匀速类时直线在 $t\to+\infty$ 有 $r/t$ 的极限小于一，也是同一结果。固定 $t$ 而 $r\to\infty$，则 $u\to-\infty$、$v\to+\infty$，落在 $i^0$。

## 53.3　无穷远在图中有限，不表示原仿射长度有限

对于固定 $u=u_0$ 的向外径向 Minkowski 零测地线，可取 $v$ 为其仿射参数（沿固定空间方向为直线）。由第五十章 (50.3)，在 $\widehat g$ 下的新仿射参数满足
$$
 d\widehat\lambda=\Omega^2\,dv
      =\frac{4\,dv}{(1+u_0^2)(1+v^2)}.
$$
所以当 $v$ 从有限 $v_0$ 走到 $+\infty$，新仿射增量为
$$
 \widehat\lambda(\infty)-\widehat\lambda(v_0)
  =\frac4{1+u_0^2}
       \left(\frac\pi2-\arctan v_0\right)<\infty.
 \tag{53.5}
$$
而原 Minkowski 仿射参数的增量是无穷。故将光线终点画进有限图区与原平直时空的零测地线完备性没有矛盾。这里是新度量 $\widehat g$ 的有限仿射长度，不能把它当作物理度量 $g$ 下的仿射长度。

## 53.4　径向自由波的共形改写

第五十一章在四维证明 $L_g=\Box_g-\operatorname{Scal}_g/6$ 的共形协变。Minkowski 中 $\operatorname{Scal}_g=0$。对于 $\widehat g=\Omega^2 g$，令 $\widehat\phi=\Omega^{-1}\phi$，则
$$
 L_{\widehat g}\widehat\phi=\Omega^{-3}\Box_g\phi .
 \tag{53.6}
$$
Einstein 静态圆柱的标量曲率为 $6$（空间单位三球常截面曲率一，时间方向平直），所以若原波满足 $\Box_g\phi=0$，则
$(\Box_{\widehat g}-1)\widehat\phi=0$ 在原时空对应的内域成立。

**例题 53.3（具有紧支撑的径向波剖面）。** 对只依赖 $(t,r)$ 的标量函数，Minkowski 的球对称波算子为
$$
 \Box_g\phi=-\phi_{tt}+\frac1{r^2}\partial_r(r^2\phi_r),\quad r>0.
$$
令 $\chi=r\phi$，则 $r\Box_g\phi=-\chi_{tt}+\chi_{rr}$。取任意 $F\in C_c^\infty(\mathbb R)$，$\chi(t,r)=F(t-r)-F(t+r)$ 满足一维波方程且在 $r=0$ 为零。因此
$$
 \phi(t,r)=\frac{F(u)-F(v)}r,\qquad
 \widehat\phi(T,R)=\frac{F(\tan U)-F(\tan V)}{\sin R}.
 \tag{53.7}
$$
前者可在物理中心 $r=0$ 光滑延拓：Taylor 展开中分子是 $r$ 的奇函数，商是偶的光滑函数，中心值 $-2F'(t)$，与球对称 Cartesian 延拓相容。后者由 $\Omega r=\sin R$ 精确得到。

在未来零无穷远内部，$U$ 为有限内部值且 $V\to\pi/2$，由于 $F$ 紧支撑，$F(\tan V)$ 最终恒零，因此在该部分边界
$$
 \widehat\phi|_{\mathscr I^+}
     =\frac{F(\tan U)}{\sin R},
 \qquad R=\pi/2-U\in(0,\pi).
 \tag{53.8}
$$
右侧在 $\mathscr I^+$ 的内部光滑，也体现辐射幅度 $r\phi\to F(u)$。这里用一个明确紧支撑的自由波实例展示共形边界值；一般初值的衰减、边界正则性和完整散射理论仍需额外证明，不能从单个例题推出全体波的边界行为。

## 习题

<div data-mb-exercise="ch53-ex01">

**练习 53.1。** 由 $U=(T-R)/2,V=(T+R)/2$ 及 $t=(\tan V+\tan U)/2,r=(\tan V-\tan U)/2$ 推导显式逆变换 (53.4)。

</div>

<div data-mb-exercise="ch53-ex02">

**练习 53.2。** 对原时空的径向入射零线 $v=v_0$，让 $u\to-\infty$，求其在共形圆柱边界对应的位置及从 $u=-\infty$ 到有限 $u_0$ 的 $\widehat g$ 仿射长度（选择原参数为 $u$）。

</div>

<div data-mb-exercise="ch53-ex03">

**练习 53.3。** 证明时空中 $t=0$ 的整个空间切片对应于 $T=0,0\le R<\pi$ 的三球面，且 $r\to\infty$ 时 $R\to\pi$。计算该切片上 $\Omega$ 关于 $r$ 的表达式。

</div>

<div data-mb-exercise="ch53-ex04">

**练习 53.4。** 对例题53.3 的紧支撑剖面 $F$，求过去零无穷远内部的 $\widehat\phi$ 边界值，并解释符号与未来零无穷远处为何不同。

</div>

<div data-mb-exercise="ch53-ex05">

**练习 53.5。** 对仅依赖 $(T,R)$ 的光滑标量函数 $f$，证明 $\Box_{\widehat g}f=-f_{TT}+f_{RR}+2\cot R\,f_R$（$0<R<\pi$）。若令 $f=w/\sin R$，直接计算并验证 $(\Box_{\widehat g}-1)f=(-w_{TT}+w_{RR})/\sin R$。

</div>
