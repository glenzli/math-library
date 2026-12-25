# 第四十九章　宇宙的过去聚焦是否一定意味着时空曲率无穷大

第 48 章给出类时测地线束的 Raychaudhuri 方程与有限时聚焦界。对于一个均匀各向同性的宇宙模型，不同共动观测者之间的距离都由同一个尺度因子伸缩，剪切和涡量恰好消失，因而那些抽象矩阵公式可以变成一个直接观察尺度因子的条件。本章用 FLRW 度量落实这一点，并严格区分过去的共动聚焦、坐标域失效及曲率真正发散。

## 49.1　共动测地线束的三个空间方向都按同一因子伸缩

取恒定空间截面曲率 $k\in\{-1,0,1\}$ 的三维 Riemann 度量 $\gamma_k$，定义时空
$$
 ds^2=-dt^2+a(t)^2\gamma_k,\qquad a(t)>0 ,
 \tag{49.1}
$$
其中 $a$ 至少二次可微（以下曲率计算按通常光滑性理解），$t$ 是共动世界线的固有时。沿共动线 $U=\partial_t$，度量的 $tt$ 项为常数且 $ti$ 交叉项为零，所以 $\nabla_U U=0$。置 $\mathcal H(t)=\dot a(t)/a(t)$。

**命题 49.1（共动形变与 Ricci 收敛量）。** 对共动束，在沿线平行的空间正交基内，
$$
 B=\mathcal H I,\quad\theta=3\mathcal H,\quad S=\Omega=0,
 \qquad
 \operatorname{Ric}(U,U)=-3\frac{\ddot a}{a}.
 \tag{49.2}
$$

**证明。** 取空间底流形的局部正交单位基 $\bar E_i$，沿固定共动线归一为 $E_i=a^{-1}\bar E_i$。由 (49.1) 的 Levi–Civita 联络，
$$
 \nabla_U E_i=0,\qquad \nabla_{E_i}U=\mathcal H E_i.
$$
例如在空间坐标下 $\Gamma^i{}_{0j}=(\dot a/a)\delta^i{}_j$，恰好消去 $a^{-1}$ 的时间导数。共动标记的坐标间距不随时间改变，其正交位移矩阵按 $a(t)$ 伸缩；故 $B=\mathcal H I$、剪切和涡量为零。将其代入 (48.3)，得
$$
 3\dot{\mathcal H}=-3\mathcal H^2-\operatorname{Ric}(U,U).
$$
因 $\dot{\mathcal H}+\mathcal H^2=\ddot a/a$，即得 (49.2)。证毕。

因此沿共动束的 Ricci 收敛条件 $\operatorname{Ric}(U,U)\ge0$，等价于尺度因子凹 $\ddot a\le0$。它不是直接在说宇宙必须收缩，而是关于已有膨胀速度怎样随固有时改变的条件。

## 49.2　用 Einstein 方程表达共动的收敛条件

若假设 FLRW 度量满足含宇宙学常数 $\Lambda$ 的 Einstein 方程，而且物质为共动的各向同性理想流体，采用 $c=1$，其能动张量为
$$
 T=(\rho+p)U^\flat\otimes U^\flat+p g,\qquad
 T(U,U)=\rho,\qquad \operatorname{tr}_g T=-\rho+3p.
$$
其中 $\rho$ 为能量密度，$p$ 为压力，$U^\flat=g(U,\cdot)$。在我们的曲率与号型约定中，四维迹反转的 Einstein 方程是
$$
 \operatorname{Ric}=8\pi G\left(T-\tfrac12(\operatorname{tr}_g T)g\right)
                  +\Lambda g.
$$
作用在 $U,U$ 上且用 $g(U,U)=-1$，便得到
$$
 \operatorname{Ric}(U,U)=4\pi G(\rho+3p)-\Lambda,
 \qquad
 \frac{\ddot a}{a}=-\frac{4\pi G}{3}(\rho+3p)+\frac{\Lambda}{3}.
 \tag{49.3}
$$
故相对于共动类时束，$\rho+3p\ge\Lambda/(4\pi G)$ 正是其汇聚条件。这里是在给定流体状态和 Einstein 方程下计算的；不是从任意给定的 $a(t)$ 先验假定某种流体存在，也不是说共动方向上的收敛条件自动给出所有其他单位类时方向上的完整强能量条件。

**定理 49.2（膨胀且凹的尺度因子的过去界限）。** 假定在 $t_0$ 处 $a(t_0)>0$、$\mathcal H(t_0)=H_0>0$，且在包含 $t_0$ 的某一过去区间内 $a>0$、$\ddot a\le0$。则该 FLRW 正尺度因子所在的区间不能包含 $t\le t_0-1/H_0$。等价地，在保持这些条件的情况下，向过去追踪的正尺度因子时间长度至多为 $1/H_0$。

**证明。** 由 $\ddot a\le0$，凹函数不超过其任一切线：
$$
 a(t)\le a(t_0)+\dot a(t_0)(t-t_0)
       =a(t_0)[1+H_0(t-t_0)]\qquad(t\le t_0).
$$
若区间包含 $t\le t_0-1/H_0$，右侧非正，与 $a(t)>0$ 矛盾。证毕。

用定理 48.4 同样可得到这个界限：改用过去指向的单位切向量，初始膨胀率变为 $-3H_0<0$，Ricci 二次型仍相同，故聚焦时间上界是 $3/(3H_0)=1/H_0$。不过定理 49.2 只说明正尺度因子且凹的过去区间必须停止，或相关条件必须失效；它不自动判定停止处是最大时空的不可延拓边界。

## 49.3　用曲率不变量检验边界的性质

为了区别几何奇异与坐标图失效，可以计算不依赖坐标选择的 Riemann 曲率平方缩并
$$
 K=R_{\mu\nu\rho\sigma}R^{\mu\nu\rho\sigma}.
$$
对 FLRW 时空有下面一个有用的显式表达式。

**定理 49.3（FLRW 曲率平方）。** 对 (49.1)，
$$
 K=12\left[\left(\frac{\ddot a}{a}\right)^2+
 \left(\frac{\dot a^2+k}{a^2}\right)^2\right].
 \tag{49.4}
$$

**证明。** 在 $U$ 及 $E_i=a^{-1}\bar E_i$ 的正交标架内，混合联络满足
$$
 \nabla_UU=0,\quad\nabla_UE_i=0,\quad
 \nabla_{E_i}U=\mathcal H E_i,\quad
 \nabla_{E_i}E_j=a^{-1}\sum_\ell
       \bar\Gamma_{ij}^{\ell}E_\ell+\mathcal H\delta_{ij}U ,
$$
其中 $\bar\Gamma$ 是空间基 $\bar E_i$ 下的 $\gamma_k$ 联络系数。这些式子由 metric compatibility、无挠及 (49.1) 得到。将其代入曲率定义，可得
$$
 \begin{aligned}
 \langle\mathsf R(E_i,U)U,E_j\rangle
 &=-\frac{\ddot a}{a}\delta_{ij},\\
 \langle\mathsf R(E_i,E_j)E_\ell,E_m\rangle
 &=\left(\frac{k}{a^2}+\mathcal H^2\right)
      (\delta_{j\ell}\delta_{im}-\delta_{i\ell}\delta_{jm}).
 \end{aligned}
$$
第一条也可由 (48.1) 及共动 Jacobi 矩阵 $A=a(t)I/a(t_0)$ 得到。第二条的空间联络部分给 $k/a^2$（常曲率空间的正交标架公式），时间联络的两个 $\mathcal H$ 交叉项给 $\mathcal H^2$。有恰一个时间指标的曲率分量都为零：$[E_i,U]=\mathcal H E_i$，由上面的联络直接得 $\mathsf R(E_i,U)E_j=-(\dot{\mathcal H}+\mathcal H^2)\delta_{ij}U$，其空间分量为零，再用曲率的指标对称性即可。于是只剩三组时间—空间平面（各含同样的 $\ddot a/a$ 系数）和三组纯空间平面（各含同样的 $(\dot a^2+k)/a^2$ 系数）。在平方缩并中，每个独立平面分量由 Riemann 的指标反对称性出现四次，时间—空间组含两个时间指标所以提升指标后符号为正。相加即得 (49.4)。证毕。

若某条曲线上 $K$ 发散，任何将这条曲线延拓至一个光滑 Lorentz 度量的有限点的延拓都不可能存在，因为光滑度量的曲率不变量在该点附近必须连续有限。反过来，$K$ 有限并不能单独证明有光滑延拓：它只是诸多曲率不变量之一，还需要进一步寻找延拓或其它性质。下面比较两个 $a$ 在有限过去时刻变成零的模型。

**例 49.4（平直空间的幂律模型）。** 取 $k=0$、$a(t)=A t^p$、$A>0,p>0,t>0$。由 (49.4)
$$
 K=12[p^2(p-1)^2+p^4]t^{-4}.
 \tag{49.5}
$$
系数严格正，故在 $t\downarrow0$ 时发散。特别地，平直尘埃幂律 $p=2/3$ 和辐射幂律 $p=1/2$ 都有这一性质；共动世界线的过去固有时长度到 $t=0$ 是有限的，并且沿它们曲率标量已发散，所以不是单纯的平滑坐标退化。

**例 49.5（Milne 时空：尺度因子为零，却是平直 Minkowski 的一块）。** 取 $k=-1$、$a(t)=t$、$t>0$，将双曲三空间写作 $\gamma_{-1}=d\chi^2+\sinh^2\chi\,d\Omega^2$。式 (49.4) 两项都为零：$\ddot a=0$、$\dot a^2+k=1-1=0$。更加直接地，引入
$$
 T=t\cosh\chi,\qquad R=t\sinh\chi .
$$
则 $-dT^2+dR^2+R^2 d\Omega^2=-dt^2+t^2(d\chi^2+\sinh^2\chi\,d\Omega^2)$，所以这个 FLRW 度量只是 Minkowski 时空未来光锥内部 $T>|R|$ 的坐标表示（$R\ge0$ 为径向坐标）。每条固定 $\chi$ 和角方向的共动世界线都是从原点发出的一条类时直线；它可以在 Minkowski 时空中跨过 $t=0$ 继续延伸。虽然共动束聚焦恰在这些直线相交之处，但时空曲率没有发散，有限长度只反映原坐标片的边界。

因此，类时聚焦的有限固有时界、所用 FLRW 坐标片的有限过去长度与真正的几何延拓失败，是三个需要逐层区分的命题。上一章的聚焦定理不自动提供最后一个；在本章的具体幂律例子中，则由曲率平方的发散另行排除了光滑延拓。

## 习题

<div data-mb-exercise="ch49-ex01">

**49.1　平直幂律的膨胀率与聚焦界。** 对 $a(t)=A t^p$、$0<p\le1$，求 $\theta$ 及 $\operatorname{Ric}(U,U)$，并核对从 $t_0$ 向过去的实际坐标长度 $t_0$ 与定理 49.2 的上界 $1/H_0$ 的关系。

</div>

<div data-mb-exercise="ch49-ex02">

**49.2　尘埃与辐射的曲率系数。** 取 $k=0$，分别令 $a(t)\propto t^{2/3}$ 和 $a(t)\propto t^{1/2}$。求 (49.4) 中的 $K$，并判断它们在 $t\downarrow0$ 是否能仅通过改变平滑坐标消除发散。

</div>

<div data-mb-exercise="ch49-ex03">

**49.3　宇宙学常数为何能抵消收敛。** 设流体的 $p=w\rho$，其中 $w$ 为常数。用 (49.3) 写出共动 Ricci 收敛条件。对 $\rho>0,\ w=-1,\Lambda=0$，判断该条件是否成立；另对无物质、$\Lambda>0$ 的情形给出同一判断。

</div>

<div data-mb-exercise="ch49-ex04">

**49.4　Milne 的共动钟可以走过原点。** 对固定 $\chi=\chi_0$ 及角方向 $\mathbf n$，把例 49.5 的共动轨迹写为 Minkowski 直线的四坐标，计算其四速度范数，说明为何这条曲线在负固有时仍有光滑类时延拓。

</div>

<div data-mb-exercise="ch49-ex05">

**49.5　指数膨胀为什么不是过去聚焦界的反例。** 在平直指数模型 $a(t)=e^{Ht}$（$H>0$）中求 $\theta,\operatorname{Ric}(U,U),K$。解释它的共动世界线可以向过去无限延伸为何不违背定理 48.4 或定理 49.2。

</div>

[查看习题解答](SOLUTIONS.md#第四十九章)
