# 第八十八章　偶圈的谱矩：从走回起点的路径看见秩一

走一个偶圈，可以把它从对面切成两条同样长的路。图极限核给每条路积上一串权重，切完后出现的正是「两点之间走指定步数」的核平方。把这个核当成算子幂看，平方积分便能用特征值写出来：正值、负值都往同一方向增加，所以不能依靠符号抵消。长圈与短圈看到的事情不完全相同；圈越来越长时，开相应次方留下的是最强的谱方向，而固定一个偶圈接近基准值，则已经能逼迫其余方向的强度一同降下来。

## 88.1 偶圈是行走核的平方积分

给对称图极限核 $W$ 定义实 Hilbert 空间 $L^2([0,1])$ 上的积分算子

$$
 (Tf)(x)=\int_0^1 W(x,y)f(y)\,dy .
$$

它是自伴的 Hilbert–Schmidt 算子：对称性给自伴，而核平方可积给 Hilbert–Schmidt 性。因此它有实特征值 $\lambda_i$（按重数列全部非零值），零特征子空间不影响以下计算。令 $W_k(x,y)$ 是 $k$ 步路径对内部点积分的核，即 $T^k$ 的核；$W_1=W$。

**引理。** 若 $k\ge2$，则

$$
 t(C_{2k},W)=\iint W_k(x,y)^2\,dx\,dy
            =\|T^k\|_{\mathrm{HS}}^2=\sum_i |\lambda_i|^{2k}.
$$

**证明。** 将偶圈的两个相对点固定为 $x,y$，两条路的内部点各自积分。两边按逆序走都得到同一个 $W_k(x,y)$，因为核对称，故乘积是平方。再由 Hilbert–Schmidt 范数等于核的 $L^2$ 范数，以及 $T^k$ 在特征向量上的特征值为 $\lambda_i^k$，得余下等式。不把 $k=1$ 称为简单二圈：它给出的 $\int W^2$ 是同一无序点对被乘两次，通常不是单边密度。

于是 $t(C_{2k},W)^{1/(2k)}$ 随 $k\ge2$ 非增，并趋于 $\|T\|_{\rm op}$。具体地，若 $\rho=\|T\|_{\rm op}>0$，则至少有一个特征值绝对值为 $\rho$，且

$$
 \rho\le\left(\sum_i|\lambda_i|^{2k}\right)^{1/(2k)}
 \le \rho\left(\frac{\sum_i|\lambda_i|^2}{\rho^2}\right)^{1/(2k)}.
$$

非增性来自非负数列的 $\ell^p$ 范数非增：以较低幂的范数归一化后每项至多一，提高幂次只会减小和。$\rho=0$ 则所有这些量都是零。

## 88.2 为什么最少只能是一根谱轴

记 $\mathbf1$ 为常数一函数，$J$ 为正交投影 $Jf=\langle\mathbf1,f\rangle\mathbf1$，而 $e=\langle\mathbf1,T\mathbf1\rangle$ 是边密度。若 $e>0$，谱定理给正的最大特征值 $\lambda\ge e$，因为 Rayleigh 商 $\langle\mathbf1,T\mathbf1\rangle=e$ 不超过谱的上端。对偶数 $p=2k\ge4$，则

$$
 t(C_p,W)=\sum_i|\lambda_i|^p\ge\lambda^p\ge e^p.
$$

若取等，只有 $\lambda=e$ 这一项非零，而且 $\mathbf1$ 的 Rayleigh 商达到它。令 $u$ 为相应单位特征向量，便有 $e=e|\langle\mathbf1,u\rangle|^2$，从而 $u=\pm\mathbf1$、$T=eJ$。积分核唯一性（算子差的 Hilbert–Schmidt 范数等于核差的平方积分之平方根）给出 $W=e$ 几乎处处。若 $e=0$ 则 $W=0$ 几乎处处，本来也如此。反向由常数核直接核对。

在[二色三角形的取等例](84_goodman_monochromatic_triangles_and_mantel_graphon_equality.md)中，平衡完全二部核有正、负两个大小相等的非零特征值。偶圈让两个值的贡献相加，奇圈则可一个抵消另一个；不能直接用前述证明对奇圈给同样的下界。

## 88.3 近似一个谱轴就近似常数核

**定理。** 对固定偶数 $p\ge4$，令 $\delta=(t(C_p,W)-e^p)^{1/p}$，则

$$
 \|W-e\|_\square\le \|T-eJ\|_{\rm op}\le4\delta.
$$

**证明。** 左侧不等式只需对任意集合 $S,T_0$ 把矩形积分写成 $\langle\mathbf1_S,(T-eJ)\mathbf1_{T_0}\rangle$，两个指示函数的 $L^2$ 范数都不超过一。若 $e=0$ 或 $\delta=0$，上节已完成证明。以下取 $\lambda$ 的单位特征向量 $u$，令 $Q$ 投影到它所张成的直线，$R=T-\lambda Q$。所有其余特征值的 $p$ 次绝对矩之和不超过 $\delta^p$，故 $\|R\|_{\rm op}\le\delta$。又 $\lambda^p-e^p\le\delta^p$，于是 $\lambda-e\le\delta$，并由 $x^p$ 的凸性得到 $\lambda-e\le\delta^p/(p e^{p-1})$。令 $\alpha=\langle u,\mathbf1\rangle$，则 $\|Q-J\|_{\rm op}=\sqrt{1-\alpha^2}$：在两条直线所张成的平面内，投影差的迹为零、行列式为 $-(1-\alpha^2)$；平面退化成一条直线时两投影相同。

若 $\delta\ge e/2$，由分解 $T-eJ=R+(\lambda-e)Q+e(Q-J)$ 和 $\|Q-J\|_{\rm op}\le1$ 得上界 $2\delta+e\le4\delta$。否则由 $R u=0$，

$$
 e=\langle\mathbf1,T\mathbf1\rangle
 \le\lambda\alpha^2+\delta(1-\alpha^2),
 \qquad
 e\sqrt{1-\alpha^2}
 \le \sqrt{2/p}\,e(\delta/e)^{p/2}\le\delta .
$$

中间式用了 $\lambda-\delta\ge e/2$，以及上面的 $\lambda-e$ 凸性界。于是同一分解给上界 $3\delta$，也满足所需。这里的常数没有求最优；$p=4$ 时可与前面更细的[四圈估计](78_four_cycle_quasirandomness_and_quantitative_stability.md)对照。

## 习题

<div data-mb-exercise="ch88-ex01">

求平衡完全二部核的所有非零特征值，并据此给出每个偶圈 $C_{2k}$（$k\ge2$）的密度。另解释同一核为什么没有奇圈。

</div>

<div data-mb-exercise="ch88-ex02">

若 $t(C_4,W)^{1/4}=t(C_6,W)^{1/6}>0$，证明 $T$ 只有一个非零特征值（按重数计）。这是否已经迫使 $W$ 是常数核？给理由或反例。

</div>

<div data-mb-exercise="ch88-ex03">

用常数核 $W=1/2$ 说明 $\int W^2$ 和单边密度不是同一个量。若 $W$ 是零一核，这两个量又有什么关系？

</div>

<div data-mb-exercise="ch88-ex04">

令 $f$ 在前后两个半区分别为 $1,-1$，$W=e+b f\otimes f$，其中 $0<|b|\le\min(e,1-e)$。对任一固定偶数 $p\ge4$，求 $t(C_p,W)-e^p$ 和 $\|W-e\|_\square$，说明估计的 $1/p$ 次方指数不能统一改大。

</div>

<div data-mb-exercise="ch88-ex05">

若若干图极限核 $W_n$ 的边密度是 $e_n$，且对固定偶数 $p\ge4$ 有 $t(C_p,W_n)-e_n^p\to0$，证明对每张固定小图 $F$，$t(F,W_n)-e_n^{|E(F)|}\to0$。不假定 $e_n$ 收敛时，$W_n$ 一定有一个共同割极限吗？

</div>
