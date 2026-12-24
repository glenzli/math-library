# 第三十三章　把外梯度的欧氏距离换成 Bregman 距离，间隙预算还能保留下来吗

上一章的两次投影利用欧氏平方距离展开，将当前一步的场读数转化为累计变分不等式间隙。然而在不同坐标变化幅度差别很大的凸集上，单一的欧氏范数可能并不是恰当的几何尺度。前两章已建立 Bregman 距离与镜像下降，本章把它们与外梯度组合起来，构造两次以同一旧点为基准的镜像近端步。证明的核心仍然是三点恒等式，但交叉项可以通过与 Bregman 几何匹配的相对 Lipschitz 不等式控制，最后得到平均点的 Minty 间隙以及凸—凹问题的真实鞍点间隙。

## 33.1　镜像近端步的精确三点预算

令 $C\subset\mathbb R^d$ 为非空紧凸集，$\|\cdot\|$ 为某个范数，共轭的对偶范数记为 $\|\cdot\|_*$。取光滑函数 $h$ 定义在包含 $C$ 的凸邻域中，连续可微并对该范数 $1$-强凸，即
$$
 D_h(u,x):=h(u)-h(x)-\langle\nabla h(x),u-x\rangle
          \ge\tfrac12\|u-x\|^2\qquad(u,x\in C).
 \tag{33.1}
$$
一般 $D_h$ 不对称，并不满足普通三角不等式，所以后续每一次出现 $D_h(u,x)$ 时都需保留其正确参数顺序。

给旧点 $x\in C$、线性读数 $\xi$ 与步长 $\gamma>0$，定义
$$
         \mathcal P_x(\gamma\xi)=
          \arg\min_{u\in C}\{\gamma\langle\xi,u\rangle+D_h(u,x)\}.
 \tag{33.2}
$$
目标连续，$C$ 紧给出极小值；目标对 $u$ 强凸，极小点唯一。若 $y=\mathcal P_x(\gamma\xi)$，由一阶最优性条件，对每个 $z\in C$ 有
$$
 \langle\gamma\xi+\nabla h(y)-\nabla h(x),z-y\rangle\ge0 .
$$
再由第30章的三点恒等式，
$$
 \gamma\langle\xi,y-z\rangle
    \le D_h(z,x)-D_h(z,y)-D_h(y,x).
 \tag{33.3}
$$
这条不等式来自在凸集上实际解一个线性项加 Bregman 距离的子问题。若 $h(x)=\|x\|_2^2/2$，则 $\mathcal P_x(\gamma\xi)=P_C(x-\gamma\xi)$，故确实推广了上一章的投影步。

## 33.2　同一旧点上的两次镜像步

令 $F:C\to(\mathbb R^d)^*$ 为单调算子。给定 $\gamma>0$，镜像外梯度（Mirror-Prox）一步为
$$
           y=\mathcal P_x(\gamma F(x)),\qquad
           x^+=\mathcal P_x(\gamma F(y)).
 \tag{33.4}
$$
两次近端计算的基准点都为旧点 $x$。若将第二个基准点误写为 $y$，便改成另一算法，以下望远镜预算不一定成立。

为了控制第二次读数变化，设存在 $L_{\mathrm r}>0$，对所有 $x,y,z\in C$ 满足
$$
  \langle F(y)-F(x),y-z\rangle
       \le L_{\mathrm r}\bigl(D_h(y,x)+D_h(z,y)\bigr).
 \tag{33.5}
$$
本章把它称为相对于 $h$ 的 Lipschitz 型条件。它与标量函数 $F=\nabla f$ 情形的相对光滑性不是同一个定义：此处直接控制三个点的算子交叉项。

**命题 33.1（一个充分条件）。** 若 $F$ 对范数和对偶范数满足 $\|F(y)-F(x)\|_*\le L\|y-x\|$，则 (33.5) 可取 $L_{\mathrm r}=L$。

**证明。** Hölder 不等式、$2ab\le a^2+b^2$ 以及 (33.1) 依次给
$$
 \langle F(y)-F(x),y-z\rangle
 \le L\|y-x\|\|y-z\|
 \le\tfrac L2(\|y-x\|^2+\|z-y\|^2)
 \le L(D_h(y,x)+D_h(z,y)).
$$
证毕。

条件 (33.5) 不要求先在某一特定欧氏范数下给出 Lipschitz 常数。不过必须验证它本身或充分条件，不能仅凭观察到某次近端迭代稳定就假设常数成立。

**定理 33.2（镜像外梯度的一步预算）。** 在 (33.5) 下，若 $0<\gamma\le1/L_{\mathrm r}$，则对于任意 $z\in C$，
$$
 \begin{aligned}
 \gamma\langle F(y),y-z\rangle
 &\le D_h(z,x)-D_h(z,x^+)\\
 &\quad-(1-\gamma L_{\mathrm r})
                  (D_h(y,x)+D_h(x^+,y)).
 \end{aligned}
 \tag{33.6}
$$

**证明。** 对第二次近端步，在 (33.3) 取 $\xi=F(y)$ 与新点 $x^+$，有
$$
 \gamma\langle F(y),x^+-z\rangle
    \le D_h(z,x)-D_h(z,x^+)-D_h(x^+,x).
$$
对第一次近端步，用 $\xi=F(x)$ 且测试点选 $x^+$，有
$$
 \gamma\langle F(x),y-x^+\rangle
    \le D_h(x^+,x)-D_h(x^+,y)-D_h(y,x).
$$
将上式右边的场内积换成 $\gamma\langle F(y),y-x^+\rangle$ 时，需另加 $\gamma\langle F(y)-F(x),y-x^+\rangle$。两段不等式相加，$D_h(x^+,x)$ 消去，留下
$$
 D_h(z,x)-D_h(z,x^+)-D_h(x^+,y)-D_h(y,x)
    +\gamma\langle F(y)-F(x),y-x^+\rangle .
$$
最后用 (33.5) 以 $z=x^+$ 控制交叉项，即得 (33.6)。

在 Euclid 二次距离下，(33.6) 乘二之后就是 (32.4)。这说明上一章平方距离的各项恰对应 Bregman 三点预算中的特定顺序，并非只需将范数平方机械地换成任意非对称距离。

## 33.3　平均点的 Minty 与鞍点间隙

假设 $F$ 单调。固定步长 $0<\gamma\le1/L_{\mathrm r}$，迭代 (33.4)，令
$$
    \bar y_N=\frac1N\sum_{k=0}^{N-1}y_k,\qquad
    \Omega_h=\max_{z\in C}D_h(z,x_0).
$$
由于 $h$ 连续可微且 $C$ 紧，$\Omega_h$ 是有限实数。

**定理 33.3（平均间隙界）。** 对任意 $z\in C$，
$$
 \frac1N\sum_{k=0}^{N-1}\langle F(y_k),y_k-z\rangle
      \le \frac{D_h(z,x_0)}{\gamma N}.
 \tag{33.7}
$$
特别地，平均点的 Minty 间隙满足
$$
    G_{\mathrm M}(\bar y_N)
      :=\sup_{z\in C}\langle F(z),\bar y_N-z\rangle
      \le \frac{\Omega_h}{\gamma N}.
 \tag{33.8}
$$

**证明。** 对固定 $z$ 在 (33.6) 中舍弃非正项，再对全部迭代求和。所有中间的 $D_h(z,x_k)$ 项望远镜相消，最后的 $D_h(z,x_N)$ 由非负性可舍去。除以 $\gamma N$ 得 (33.7)。由单调性 $\langle F(z),y_k-z\rangle\le\langle F(y_k),y_k-z\rangle$，求和再除以 $N$，得到对每个 $z$ 的相应界。对 $z\in C$ 取上确界即得 (33.8)，且 $\bar y_N\in C$ 由凸性保证。

保留 (33.7) 的原因是它比只报告 Minty 间隙更直接地适用于凸—凹鞍点问题。设 $C=C_u\times C_v$，$C_u,C_v$ 均非空紧凸，函数 $\varphi(u,v)$ 可微，对 $u$ 凸、对 $v$ 凹。取关联算子
$$
         F(u,v)=(\nabla_u\varphi(u,v),-\nabla_v\varphi(u,v)).
$$
对 $x=(u,v)$、$z=(s,t)$，凸及凹的一阶不等式给
$$
       \varphi(u,t)-\varphi(s,v)
                 \le \langle F(x),x-z\rangle.
 \tag{33.9}
$$
交换 $x,z$ 并相加即得 $\langle F(x)-F(z),x-z\rangle\ge0$，所以该算子单调。

**推论 33.4（真实鞍点间隙）。** 若该鞍点算子还满足 (33.5)，令 $\bar y_N=(\bar u_N,\bar v_N)$，则
$$
 \max_{t\in C_v}\varphi(\bar u_N,t)
   -\min_{s\in C_u}\varphi(s,\bar v_N)
      \le \frac{\Omega_h}{\gamma N}.
 \tag{33.10}
$$

**证明。** 对固定 $s,t$，凸性及凹性分别给
$$
 \varphi(\bar u_N,t)-\varphi(s,\bar v_N)
 \le\frac1N\sum_{k=0}^{N-1}
                 \bigl(\varphi(u_k^y,t)-\varphi(s,v_k^y)\bigr).
$$
利用 (33.9) 对每一试探点估计右侧，再由 (33.7) 以 $z=(s,t)$ 给 $\Omega_h/(\gamma N)$。最后在两个可行集分别取最优测试点（连续性及紧性保证极值存在），即可得到 (33.10)。

一般的 Minty 场间隙和鞍点函数的极值差不必数值相同；这里直接利用保存场读数位于试探点的式 (33.7)，再通过凸—凹结构推出函数鞍点差的上界，没有把二者当作同一个量。

## 33.4　二次镜像的坐标度量如何改变常数

一个显式的非欧氏选择是正定矩阵 $H$，以
$$
 h(x)=\tfrac12 x^{\mathsf T}Hx,\qquad
 \|x\|_H=\sqrt{x^{\mathsf T}Hx}
$$
定义距离。此时 $D_h(u,x)=\tfrac12\|u-x\|_H^2$，对偶范数为 $\|\xi\|_{H^{-1}}$。若 $P_C^H$ 表示在 $H$ 加权平方距离中的投影，则配平方得
$$
       \mathcal P_x(\gamma\xi)=P_C^H(x-\gamma H^{-1}\xi).
$$
当 $F(x)=Mx+b$ 时，范数与对偶范数匹配的 Lipschitz 常数可取
$$
       L_H=\|H^{-1/2}MH^{-1/2}\|_2.
 \tag{33.11}
$$
因为 $\|M(u-v)\|_{H^{-1}}$ 恰为 $H^{-1/2}MH^{-1/2}$ 作用在 $H^{1/2}(u-v)$ 后的 Euclid 范数。在全空间上这是最佳常数；若 $C$ 只存在某些方向的差向量，它仍是一个有效上界。大特征尺度的方向可通过选择 $H$ 改变步长允许范围，但同时改变初始距离 $\Omega_h$。仅使 (33.11) 变小，不自动意味着 (33.8) 的整体界变小；必须比较 $L_H\Omega_h$ 等真正进入预算的量。

这一类镜像距离可以完全通过有限矩阵平方配方与算子范数检验证书。对更一般的非二次 $h$，上述证明仍保留，只需直接验证三点预算 (33.5)，不必寻找一个根本不存在的全局二次度量。

## 33.5　习题

<div data-mb-exercise="ch33-ex01">

**33.1** 对 $h(x)=\|x\|_2^2/2$，由 (33.2) 直接配方求出镜像近端步，并证明镜像外梯度与上一章投影外梯度完全相同。

</div>

<div data-mb-exercise="ch33-ex02">

**33.2** 在 $\mathbb R^2$ 中取 $H=\operatorname{diag}(4,1)$、$F(x)=\operatorname{diag}(8,2)x$。求 $L_H$，并给定理33.2 所允许的步长范围。与普通 Euclid 范数常数比较。

</div>

<div data-mb-exercise="ch33-ex03">

**33.3** 对鞍点问题 $\varphi(u,v)=uv$，$C=[-1,1]^2$，取 Euclid 二次镜像、$x_0=(1,0)$、$\gamma=1/2$。计算 $\Omega_h$ 及 $L$，由推论33.4 给 $\bar y_N=(\bar u_N,\bar v_N)$ 的函数鞍间隙上界，并将间隙显式写成坐标的绝对值之和。

</div>

<div data-mb-exercise="ch33-ex04">

**33.4** 若 $L_{\mathrm r}=3$、$\gamma=1/6$，而 $\Omega_h$ 已验证不超过 $2$，计算 $N=300$ 时平均 Minty 间隙的上界，并指出 (33.6) 的两个非负 Bregman 余量保留了多大系数。

</div>

<div data-mb-exercise="ch33-ex05">

**33.5** 对 $F$ 单调且 (33.5) 成立，只给定可行集在镜像距离中的有限 $\Omega_h$。证明 (33.8) 的求和中平均的是试探点 $y_k$，并解释为何该证明没有自动给出最后点 $x_N$ 的同一间隙上界。

</div>

[查看习题解答](SOLUTIONS.md#第三十三章)
