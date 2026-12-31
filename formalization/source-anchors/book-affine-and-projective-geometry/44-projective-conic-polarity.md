# #h-f0496abf917a4261 极性的互逆、互易与坐标变换

## #h-00d8acbc2ec78b63 命题 6.6（极性）

**命题 6.6（极性）。** 极点与极线的对应互为逆，它们合称 $q$ 的极性。对任意 $P,Q$，有
$$
Q\in P^\perp\quad\Longleftrightarrow\quad P\in Q^\perp.
$$
过 $P$ 的曲线切线的切点集合，是 $C_q\cap P^\perp$。若用新坐标 $r'=Mr$ 且 $M$ 可逆，矩阵 $A$ 变为 $A'=M^{-\mathsf T}AM^{-1}$，极线的系数随之变为 $M^{-\mathsf T}Ap$。

**证明。** $P^\perp$ 的系数列可取 $Ap$，而 $A^{-1}(Ap)=p$、$A(A^{-1}a)=a$，说明这两个操作互逆，也与代表的缩放相容。互易性就是 $B(p,r)=B(r,p)$。对 $X\in C_q$，由定理 6.3，$P\in T_X C_q$ 等价于 $P\in X^\perp$，再由互易性等价于 $X\in P^\perp$。最后，将 $r=M^{-1}r'$ 代入 $q(r)$ 得到 $A'$；对 $p'=Mp$，有 $A'p'=M^{-\mathsf T}Ap$，正是第五章命题 5.9 的直线变换公式。
