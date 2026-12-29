# #h-c723ec077b9dc156 真带标号双标记树深度总和指数生成函数

习题 #h-cc106c8dde645893（练习12.3）：对所有真实带标号根树及每一个标记顶点累加图深度，真实 EGF 为 T(z)^2/(1−T(z))^2，四点真图深度总和312。

定义 pointedDepth 为真实 DoublyPointedTree 上的 SimpleGraph.dist，totalPointedDepth 是遍历每个真实树、根、终点的有限自然数和（没有除二）。逐图深度≤n−1，将真实距离按所有 d≤n 事件分解；交换有限求和得 Σ_d d·card(DoublyPointedDistance(Fin n,d))。原(12.1)已验证每个双标记树真距离纤维的 EGF 为 T^(d+1)，乘 n! 与实际计数对应，故总深度实际 EGF 系数为有限 Σ_d d [z^n]T^(d+1)。

在真正 PowerSeries(PowerSeries ℚ) 上对外标记变量 u 实行 Mathlib formal derivative，真实求导几何式 (1−uT)F=T（Leibniz 及环运算）得到 (1−uT)^2 ∂_uF=T²。内变量次数 n 中，∂_uF 的 d 系数为 (d+1)[z^n]T^(d+2)，d≥n 时严格为0。因此 u=1 逐内系数有限求和合法（不把1错误视为普通无限形式幂级数可代入点）；严格证明其等于真实总深度 EGF。另令 depthOuterSeries=X²·derivative(geometricOuter)，其 k 次系数为自然差 k−1，常数0、一次0。由 T 的常数项0 可严格形式代入，Mathlib coeff_subst' 的 finsum 限于有限 range(n+2)，移位即前述 ∂_uF 在 u=1 的系数。对 geometricOuter(1−X)=1 求导证明 (1−X)^2·derivative geometricOuter=1，故 (1−X)^2 depthOuterSeries=X²；真实代入代数同态和 (1−T) 常数1可逆证明实际 EGF=T²(1−T)^(-2)。

用已证明的真 Lagrange/Cayley 系数精确评估 T 的前4项 z+z²+3/2 z³+8/3 z⁴。四次总深度 EGF 中 T²、2T³、3T⁴ 的真实系数贡献为4、6、3，其余项（T⁵及更高）无贡献，故系数13；真实 EGF 定义乘4!=24 得实际总深度312。原配答的系数有限性、真正外变量求导、形式代入合法性、全部数值与双标记计数语义完全验证。
