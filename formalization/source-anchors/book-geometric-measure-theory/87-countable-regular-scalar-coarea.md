# #h-9059caf9f4b888fd 非临界部分的余面积公式

设 $U\subseteq\mathbb R^d$ 开，$d\ge2$，$f:U\to\mathbb R$ 为 $C^1$。写 $\Sigma_t=f^{-1}(\{t\})$，称为水平 $t$ 的水平集。记

命题 #h-f11a1f69f2344198（非临界部分的余面积公式）：设 $g:U\to[0,\infty]$ 是非负 Borel 函数，则
$$
\int_{R_f}g(x)|\nabla f(x)|\,d\mathcal L^d(x)
=\int_{\mathbb R}
\left(\int_{\Sigma_t\cap R_f}g(x)\,d\mathscr H^{d-1}(x)\right)dt .
\tag{9.2}
$$
右边内积分是 $t$ 的 Lebesgue 可测函数，允许两边为无穷。

**证明。** 先取引理 9.1 的一个坐标邻域 $V$，把 $g$ 限制在 $V$，做 Lebesgue 换元：
$$
\int_V g|\nabla f|\,d\mathcal L^d
=\int_W g(\Psi(y,t))
 \frac{|\nabla f(\Psi(y,t))|}{|\partial_d f(\Psi(y,t))|}\,dy\,dt .
$$
该非负 Borel 被积函数可在 $W$ 外补零，Tonelli 定理给出按 $t$ 先取水平截面的积分。对固定 $t$，令 $W_t=\{y:(y,t)\in W\}$，这是开集。图 $y\mapsto(y,\phi(y,t))$ 恰好参数化 $\Sigma_t\cap V$，且第八章的图面积倍率等于（9.1）的第二项。因此带权面积公式把内积分识别为 $\int_{\Sigma_t\cap V}g\,d\mathscr H^{d-1}$。这给出局部公式及其可测性。

由于 $R_f$ 是 $\mathbb R^d$ 的开子集，可用可数个这样的坐标邻域 $V_j$ 覆盖。令 $B_j=V_j\setminus\bigcup_{i<j}V_i$，在每个 $V_j$ 对 $g\,\mathbf1_{B_j}$ 使用局部公式。$B_j$ 两两不交，且覆盖 $R_f$；所以体积端按可列可加性相加，水平集端按每个 $t$ 上的测度可加性及单调收敛相加，就得到（9.2）。这样即使一个水平集需要很多局部图，也没有把交叠部分算多次。
