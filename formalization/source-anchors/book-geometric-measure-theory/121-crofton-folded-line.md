# #h-2bb3102a26f41471 折返线段的 Crofton 计数

设 $E\subset\mathbb R^2$ 是 Borel 可数一维整流集，并且长度局部有限。取 $0\le\theta<\pi$，记
$$
u_\theta=(\cos\theta,\sin\theta),\quad
p_\theta(x)=u_\theta\cdot x,\quad
L_{\theta,t}=\{x:p_\theta(x)=t\}.
$$
$\theta$ 是截线的法向角，并不是它的切向角；$t$ 有符号，同一无向直线只在这样一个半圈中记录一次。记 $N_E(\theta,t)=\#(E\cap L_{\theta,t})$，允许为无穷。由第十一章，在 $\mathscr H^1$ 几乎每个 $x\in E$ 有近似切线，取其任一单位方向为 $\tau_E(x)$；公式中只用绝对点积，不依赖正反选择。

习题 #h-2b1a209d372147ab（折返线段的图形与参数 Crofton 计数）：令 $\gamma(s)=(1-|s-1|,0)$，$0\le s\le2$。分别用图形交点数、以及满足 $\gamma(s)\in L_{\theta,t}$ 的参数点数，写出 Crofton 积分的结果。在哪个方向上单条截线可能有无穷多个参数点？

解答 #h-52947ff54c80a4fe（对应 @h-2b1a209d372147ab）：图形是单位水平线段。若 $\cos\theta\ne0$，其内部每个投影值对应一个图形点，故按图形计的内积分为 $|\cos\theta|$；同一个图形内点除折返点外有两个参数原像，故按参数计为 $2|\cos\theta|$。各自再对 $\theta$ 积分并乘 $1/2$，得到 $1$ 和 $2$，正是图形长度及往返路径长度。若 $\theta=\pi/2$，整段都投到 $t=0$，这条截线可见无穷多个参数点；但对固定该方向，只有一个 $t$ 受影响，内积分仍为零。
