# #h-a905d871ec792714 有限部分输运的强对偶与价格势函数

命题 #h-3489bccd1bbf2f8a（有限强对偶）：设正负端点分别为 $x_i,y_j$，容量 $a_i,b_j\ge0$，尺度 $\lambda>0$，可行 $z_{ij}\ge0$ 的行和、列和分别受 $a_i,b_j$ 支配。

只剩推出和 $\min C_\lambda$ 一样好的测试函数。记 $d_{ij}=|x_i-y_j|$。最小化 (34.2) 等价于在有限配对多面体上最大化节省 $\sum_{ij}(2-\lambda d_{ij})z_{ij}$。由有限维线性规划强对偶，其最大值等于
$$
\min_{u_i,v_j\ge0}
\left\{\sum_i a_i u_i+\sum_j b_j v_j:\quad
u_i+v_j\ge2-\lambda d_{ij}\right\}.
\tag{34.4}
$$
配对可行集非空且有界，故最优值有限，线性规划的定理给出可达到的对偶值。取一组最优 $u,v$，令

命题 #h-75ba7ae044a0ddd2（价格势函数）：给定非负价格 $u_i,v_j$，满足 $u_i+v_j\ge2-\lambda|x_i-y_j|$。正端点列表非空时，取
$$
\varphi(z)=
\min\!\left(1,\ \max\!\left(-1,\ \max_i\{1-u_i-\lambda|x_i-z|\}\right)\right).
\tag{34.5}
$$
每个被取最大值的函数的 Lipschitz 常数不超过 $\lambda$，取有限最大值和截断仍保持此界。因 $u_i\ge0$，在 $x_i$ 上有 $\varphi(x_i)\ge1-u_i$；由对偶约束，未截断的最大值在 $y_j$ 上至多为 $v_j-1$，且 $v_j-1\ge-1$，故 $\varphi(y_j)\le v_j-1$。所以
