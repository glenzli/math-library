# 第十九章　不删边界自由度，怎样仍把位移贴到给定边值上

用分片一次有限元求 Poisson 方程时，最直接的做法是把边界节点设置成给定值，然后从未知量中删掉这些节点。这个办法很稳，但在多个网格或边界模型需要共享同一批自由度时，保留节点往往更方便。Nitsche 的方法不是简单把不满足边值的解罚得很重：它同时保留真实通量和一个让误差对偶公式成立的对称项，所以在有限个网格尺度上已经是一致的。

## 19.1 三个边界项分别在做什么

设 $\Omega$ 是二维连通有界多边形，$\mathcal T_h$ 为形状正则的共形三角网格，$V_h$ 是连续分片一次函数的全空间，边界上不作限制。设 Poisson 问题为 $-\Delta u=f$、$u=g$ 于 $\Gamma=\partial\Omega$，且 $u\in H^2(\Omega)$。边界边集记为 $\mathcal F_h^\Gamma$，$h_F$ 是边长，$\partial_n$ 为从内侧单元取的外法向导数。定义
$$
 \begin{aligned}
 a_h(w,v)&=(\nabla w,\nabla v)
 -\sum_{F\in\mathcal F_h^\Gamma}
          [\langle\partial_n w,v\rangle_F+\langle\partial_n v,w\rangle_F]
 +\sum_F\frac{\gamma}{h_F}\langle w,v\rangle_F,\\
 L_h(v)&=(f,v)-\sum_F\langle\partial_n v,g\rangle_F
                 +\sum_F\frac{\gamma}{h_F}\langle g,v\rangle_F .
 \end{aligned}
 \tag{19.1}
$$
试图找 $u_h\in V_h$，使 $a_h(u_h,v_h)=L_h(v_h)$ 对所有 $v_h\in V_h$ 成立。第一个通量项 $-\langle\partial_n w,v\rangle$ 补偿分部积分的边界；第二个通量项使型对称，只与解相对于给定边值的误差一起出现；罚项也只罚这个边值误差。将精确 $u$ 代入并用 $u=g$ 后，第二个通量和罚项恰好成为右侧边值数据，故 $a_h(u-u_h,v_h)=0$。单纯把 $\gamma h_F^{-1}\langle w-g,v\rangle$ 加到体积分而遗漏第一通量，通常不满足这个等式。

## 19.2 为什么罚参数要达到一个真门槛

对 $v_h\in V_h$，法导数在每条边上是常数。由三角形的面积与边长平方的比例以及每格的边数有界，得到离散逆迹估计
$$
 \sum_F h_F\|\partial_n v_h\|_F^2
       \le C_{\mathrm{tr}}\|\nabla v_h\|_2^2.
 \tag{19.2}
$$
这不是对任意 $H^1$ 函数的估计：它用了单元内的梯度为常数。写
$$
 \|v\|_D^2=\|\nabla v\|_2^2+\sum_Fh_F^{-1}\|v\|_F^2,\qquad
 \|v\|_*^2=\|v\|_D^2+\sum_Fh_F\|\partial_n v\|_F^2.
$$
由加权 Cauchy–Schwarz、(19.2) 及 $2ab\le a^2/2+2b^2$，可得
$$
 a_h(v_h,v_h)\ge\frac12\|\nabla v_h\|_2^2+
              (\gamma-2C_{\mathrm{tr}})\sum_F h_F^{-1}\|v_h\|_F^2.
 \tag{19.3}
$$
连续、常值且零边迹的函数只能是零，因此这是一个真正强制性界。选固定 $\gamma>2C_{\mathrm{tr}}$ 足以确保唯一解；最小可取值依网格和边界位置而变。用单个区间元作特别窄的对照：端点都作 Nitsche，令一维的 $h_F$ 取元长 $h$、端点积分用计数测度。对端点值 $(a,b)$，能量为 $[\gamma(a^2+b^2)-(b-a)^2]/h$，从而这个模型中正定的条件恰是 $\gamma>2$，而不是任何正罚参数都行。

## 19.3 从能量误差到均方误差

在迹和法迹有意义的分片正则函数上，(19.1) 逐项给 $|a_h(w,v)|\le C\|w\|_*\|v\|_*$。在 $V_h$ 上两范数等价。对任意 $w_h\in V_h$，用强制性与 Galerkin 正交估计 $u_h-w_h$，再以三角不等式，得
$$
 \|u-u_h\|_*\le C\inf_{w_h\in V_h}\|u-w_h\|_* .
 \tag{19.4}
$$
取节点插值 $I_hu$。设 $h=\max_{K\in\mathcal T_h}\operatorname{diam}K$；元内 $L^2$ 插值误差为 $O(h_K^2)$，梯度误差为 $O(h_K)$。缩放迹估计给边界上的 $h_F^{-1/2}\|u-I_hu\|_F$ 与 $h_F^{1/2}\|\partial_n(u-I_hu)\|_F$ 都由相邻单元上的 $C h_K |u|_{H^2(K)}$ 控制，其中后一个估计还用到了 $I_hu$ 的二阶导数为零。于是 $\|u-u_h\|_*\le C h|u|_{H^2}$。

再假设零 Dirichlet 对偶问题具 $H^2$ 正则性，例如 $\Omega$ 为凸多边形。记误差 $e=u-u_h$，解 $-\Delta z=e$、$z|_\Gamma=0$。对偶的一次分部积分和 (19.1) 的第二个通量项恰好抵消边界项，给
$$
 \|e\|_2^2=a_h(e,z)=a_h(e,z-I_hz)
   \le C h\|e\|_*\|z\|_{H^2}
   \le C h\|e\|_*\|e\|_2.
$$
于是 $\|u-u_h\|_2\le C h^2|u|_{H^2}$。这一步不仅要原问题的一致性，还要对偶问题的一致性；对比[第十六章的 DG 对偶误差](16_dg_energy_duality_and_adjoint_consistency.md)，这里不必处理内部跳跃，决定性抵消集中在外边界。

[下一章](20_parameter_robust_robin_nitsche_and_boundary_limits.md)把罚项从固定 Dirichlet 推广到 Robin 条件，并让稳定估计在 Dirichlet 与 Neumann 两个端点之间保持同一尺度。

## 习题

<div data-mb-exercise="ch19-ex01">

**19.1　从面积公式找逆迹常数。** 在三角网格上取 $h_F=|F|$，证明 (19.2) 可用 $3\max_{K,F\subset\partial K}|F|^2/|K|$ 作为 $C_{\mathrm{tr}}$。为什么形状正则使这个上界不随网格整体缩小而发散？

</div>

<div data-mb-exercise="ch19-ex02">

**19.2　一个区间元的精确阈值。** 推导该元在两个端点均弱施加边值时的二乘二矩阵、两特征向量和特征值，并给出 $\gamma=2$ 时失去控制的向量。

</div>

<div data-mb-exercise="ch19-ex03">

**19.3　非零仿射边值的补丁检验。** 取 $u(x,y)=a+bx+cy$、$f=0$、$g=u|_\Gamma$。说明任意满足强制性的网格上 Nitsche 解正好为 $u$；写出外法向通量和边界负载分别怎样参与等式。

</div>

<div data-mb-exercise="ch19-ex04">

**19.4　保住原一致性却丢掉对偶一致性。** 从 $a_h$ 中删去 $-\langle\partial_n v,w\rangle$，并从右侧删去相应的 $-\langle\partial_n v,g\rangle$。证明精确解仍满足修改的离散方程，再说明上一节对偶恒等式多了什么边界项。

</div>

<div data-mb-exercise="ch19-ex05">

**19.5　不使用插值时的最优逼近常数。** 假设离散强制常数为 $c_D$、两范数在 $V_h$ 上满足 $\|v_h\|_*\le C_{\rm tr}'\|v_h\|_D$，连续常数为 $C_a$。给 (19.4) 写出一个由这些常数组成的显式系数。

</div>
