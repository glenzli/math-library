# #h-ceb9b621f1af5f67 全局平坦函数的 Gevrey 上界与下界

对任意 $p>0$，令
$$
 F_p(x)=
 \begin{cases}
  \exp(-x^{-p}),&x>0,\\
  0,&x\le0.
 \end{cases}
$$

定理 #h-c887fa29e1e815c4（平坦函数的上界）：对每个 $p>0$，$F_p$ 在实轴上光滑，且在原点所有阶导数为零；它具有全局 Gevrey 阶
$$
 s=1+\frac1p
$$
的导数界：存在 $C_p,A_p>0$ 对所有整数 $n\ge0$，
$$
 \|F_p^{(n)}\|_\infty\le C_p A_p^n(n!)^{1+1/p}.
$$

**证明。** 对任意 $x>0$，考虑复圆盘 $|z-x|\le\theta x$，其中 $0<\theta<1$ 根据 $p$ 固定选取很小。它位于右半平面，可用其中的全纯对数定义 $z^{-p}=\exp(-p\operatorname{Log}z)$。写 $z=x(1+w)$，$|w|\le\theta$。因在 $w=0$ 有 $(1+w)^{-p}=1$，由连续性可以将 $\theta$ 选到使
$$
 \operatorname{Re}(1+w)^{-p}\ge \frac12
 \qquad(|w|\le\theta).
$$
于是这个圆盘上
$$
 |\exp(-z^{-p})|\le\exp(-cx^{-p}),\qquad c=\frac12.
$$
用 Cauchy 导数估计，
$$
 |F_p^{(n)}(x)|\le n!(\theta x)^{-n} e^{-cx^{-p}}.
$$
对每个固定 $n$，当 $x\downarrow0$ 时右端及其除以 $x$ 后都趋零。于是正轴上的任意阶导数可连续延伸为零；依次使用差商在原点检验新一阶导数恰为零，证明拼接后的 $F_p$ 光滑且全部导数平坦。

为同时控制所有 $n\ge1$，令 $r=x^{-p}>0$，最大化
$$
 x^{-n}e^{-cx^{-p}}=r^{n/p}e^{-cr}.
$$
其对数微分给最大值在 $r=n/(pc)$ 处取到，值为 $(n/(pce))^{n/p}$。利用初等阶乘下界
$$
 n!\ge(n/e)^n ,
$$
它例如来自 $\sum_{j=1}^n\log j\ge\int_1^n\log t\,dt$，便有
$$
 |F_p^{(n)}(x)|
 \le\bigl(\theta^{-1}(pc)^{-1/p}\bigr)^n (n!)^{1+1/p}.
$$
负轴导数为零，零点也为零；零阶函数本身不超过一。选择适当的 $A_p,C_p$ 即得到全部阶的全局估计。证毕。

引理 #h-d21006ffabd2b399（较低阶的平坦函数必须衰减得更快）：若 $g$ 在零处全部阶导数为零，并在 $[0,\rho]$ 满足 $|g^{(n)}|\le C A^n(n!)^\sigma$，$\sigma>1$，则存在 $c_0>0$、$\rho_0>0$ 使
$$
 |g(x)|\le C\exp(-c_0x^{-1/(\sigma-1)})
 \qquad(0<x<\rho_0).
$$

**证明。** Taylor 余项对每个整数 $n\ge1$ 给出
$$
 |g(x)|\le CA^n x^n(n!)^{\sigma-1}
 \le C(Ax\,n^{\sigma-1})^n,
$$
最后使用 $n!\le n^n$。令 $R_x=(2Ax)^{-1/(\sigma-1)}$，取 $n=\lfloor R_x\rfloor$。对于充分小的 $x$，$R_x\ge2$，从而 $n\ge R_x/2$ 且 $Ax n^{\sigma-1}\le1/2$。由此
$$
 |g(x)|\le C2^{-n}
 \le C\exp(-(\log2)R_x/2).
$$
把常数整理即得结论。证毕。

定理 #h-72947bd1eaae0e2e（临界阶的尖锐性）：若 $s=1+1/p$，则 $F_p$ 不属于原点任意邻域上的 $G^\sigma$，当 $1\le\sigma<s$。

**证明。** $\sigma=1$ 时若成立，则定理 32.2 使 $F_p$ 在原点附近实解析，其全部阶导数为零，故在附近恒为零，与正轴上的严格正值矛盾。若 $1<\sigma<s$，引理 32.4 给
$$
 e^{-x^{-p}}\le C e^{-c_0 x^{-q}},\qquad q=\frac1{\sigma-1}>p.
$$
取对数并重新整理，得
$$
 c_0x^{-q}-x^{-p}\le\log C,
$$
然而当 $x\downarrow0$ 时左侧趋于正无穷，因为 $q>p$。矛盾。故没有更低的正统 Gevrey 阶可以描述其原点附近的全部导数。证毕。
